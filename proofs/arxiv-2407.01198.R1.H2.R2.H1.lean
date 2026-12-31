import OMAReductions.R_arxiv_2407_01198_R1_H2_R2

-- Proof of arxiv-2407.01198.R1.H2.R2.H1 (|A| = 3, minDegree = 4 zero-sum cycle)
-- Credit: @csjune (formalizing the 5-state connected-deficit induction of L. D. Flowers, 2026)

namespace OMA.P_arxiv_2407_01198_R1_H2_R2_H1

open SimpleGraph Finset OMA.S_arxiv_2407_01198
open scoped Classical

/-! ### Section 1: ZMod 3 equivalence and odd-3 pure-edge absorption -/

section Absorption

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma exists_addEquiv_zmod3 (A : Type) [AddCommGroup A] [Fintype A]
    (hcard : Fintype.card A = 3) : Nonempty (A ≃+ ZMod 3) := by
  have h1 : 1 < Fintype.card A := by omega
  obtain ⟨a, ha⟩ := Fintype.exists_ne_of_one_lt_card h1 (0 : A)
  have h3 : (3 : ℕ) • a = 0 := by
    have := card_nsmul_eq_zero (x := a)
    rwa [hcard] at this
  have ha3 : a + a + a = 0 := by
    simpa [three_nsmul, add_assoc] using h3
  have ha2 : a + a ≠ 0 := by
    intro h
    apply ha
    calc a = a + 0 := (add_zero a).symm
      _ = a + (a + a) := by rw [h]
      _ = a + a + a := (add_assoc a a a).symm
      _ = 0 := ha3
  let f : ZMod 3 → A := fun k => match k.val with
    | 0 => 0
    | 1 => a
    | _ => a + a
  have hf0 : f 0 = 0 := rfl
  have hf1 : f 1 = a := rfl
  have hf2 : f 2 = a + a := rfl
  have hadd : ∀ x y : ZMod 3, f (x + y) = f x + f y := by
    intro x y
    rcases zmod3_cases x with rfl | rfl | rfl <;> rcases zmod3_cases y with rfl | rfl | rfl
    · simp [hf0]
    · simp [hf0, hf1]
    · simp [hf0, hf2]
    · simp [hf0, hf1]
    · change f 2 = f 1 + f 1; rw [hf2, hf1]
    · change f 0 = f 1 + f 2; rw [hf0, hf1, hf2, ← add_assoc, ha3]
    · simp [hf0, hf2]
    · change f 0 = f 2 + f 1; rw [hf0, hf2, hf1, ha3]
    · change f 1 = f 2 + f 2
      rw [hf1, hf2]
      calc a = a + 0 := (add_zero a).symm
        _ = a + (a + a + a) := by rw [ha3]
        _ = (a + a) + (a + a) := by abel
  let φ : ZMod 3 →+ A := ⟨⟨f, hf0⟩, hadd⟩
  have hinj : Function.Injective φ := by
    intro x y hxy
    change f x = f y at hxy
    rcases zmod3_cases x with rfl | rfl | rfl <;> rcases zmod3_cases y with rfl | rfl | rfl
    · rfl
    · exfalso; rw [hf0, hf1] at hxy; exact ha hxy.symm
    · exfalso; rw [hf0, hf2] at hxy; exact ha2 hxy.symm
    · exfalso; rw [hf1, hf0] at hxy; exact ha hxy
    · rfl
    · exfalso; rw [hf1, hf2] at hxy
      have : a + 0 = a + a := by rw [add_zero]; exact hxy
      exact ha (add_left_cancel this).symm
    · exfalso; rw [hf2, hf0] at hxy; exact ha2 hxy
    · exfalso; rw [hf2, hf1] at hxy
      have : a + a = a + 0 := by rw [add_zero]; exact hxy
      exact ha (add_left_cancel this)
    · rfl
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by simp [hcard]⟩
  exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩

def walkWeight {n : ℕ} {G : SimpleGraph (Fin n)} (w : Sym2 (Fin n) → ZMod 3)
    {u v : Fin n} (p : G.Walk u v) : ZMod 3 :=
  (p.edges.map w).sum

private lemma walk_vertex_absorb {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin n → ZMod 3)
    {u v : Fin n} (p : G.Walk u v) :
    (p.edges.map (Sym2.lift ⟨fun a b => f a + f b, fun a b => add_comm (f a) (f b)⟩)).sum + f v =
      f u + 2 * (p.support.tail.map f).sum := by
  induction p with
  | nil => simp
  | @cons x y z h q ih =>
    simp only [Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.lift_mk,
      Walk.support_cons, List.tail_cons]
    have hq : q.support = y :: q.support.tail := by
      cases q <;> rfl
    rw [hq, List.map_cons, List.sum_cons]
    linear_combination ih

private def absorbWeight {A : Type} [AddCommGroup A] {n : ℕ}
    (φ : A ≃+ ZMod 3) (wv : Fin n → A) (we : Sym2 (Fin n) → A) : Sym2 (Fin n) → ZMod 3 :=
  fun e => φ (we e) +
    2 * Sym2.lift ⟨fun a b => φ (wv a) + φ (wv b), fun a b => add_comm (φ (wv a)) (φ (wv b))⟩ e

private lemma walkWeight_absorb_closed {A : Type} [AddCommGroup A] {n : ℕ}
    {G : SimpleGraph (Fin n)} (φ : A ≃+ ZMod 3) (wv : Fin n → A) (we : Sym2 (Fin n) → A)
    {u : Fin n} (p : G.Walk u u) :
    walkWeight (absorbWeight φ wv we) p = φ (cycleWeight G wv we p) := by
  unfold walkWeight absorbWeight cycleWeight
  have hmap : ∀ (L : List (Sym2 (Fin n))) (g₁ g₂ : Sym2 (Fin n) → ZMod 3),
      (L.map (fun e => g₁ e + 2 * g₂ e)).sum = (L.map g₁).sum + 2 * (L.map g₂).sum := by
    intro L g₁ g₂
    induction L with
    | nil => simp
    | cons e L ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [hmap]
  have habs := walk_vertex_absorb (fun x => φ (wv x)) p
  have hv : (p.edges.map (Sym2.lift ⟨fun a b => φ (wv a) + φ (wv b),
      fun a b => add_comm (φ (wv a)) (φ (wv b))⟩)).sum =
      2 * (p.support.tail.map (fun x => φ (wv x))).sum := by
    linear_combination habs
  rw [hv, map_add, map_list_sum, map_list_sum, List.map_map, List.map_map]
  have hfour : ∀ x : ZMod 3, 2 * (2 * x) = x := by decide
  rw [hfour, add_comm]
  rfl

end Absorption

/-! ### Section 2: Walk, path, cycle, and connected-component combinatorics -/

section GraphTools

variable {n : ℕ}

def InSet {G : SimpleGraph (Fin n)} (U : Finset (Fin n)) {u v : Fin n} (p : G.Walk u v) : Prop :=
  ∀ z ∈ p.support, z ∈ U

def NoZeroCycle (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3) : Prop :=
  ∀ u (c : G.Walk u u), c.IsCycle → walkWeight w c ≠ 0

noncomputable def degU (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (u : Fin n) : ℕ :=
  (U.filter (G.Adj u)).card

def IsConnSet (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : Prop :=
  U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U, ∃ p : G.Walk x y, p.IsPath ∧ InSet U p

def IsTwoConn (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : Prop :=
  ∀ z ∈ U, IsConnSet G (U.erase z)

lemma walkWeight_nil {G : SimpleGraph (Fin n)} (w : Sym2 (Fin n) → ZMod 3) (u : Fin n) :
    walkWeight w (Walk.nil : G.Walk u u) = 0 := rfl

lemma walkWeight_cons {G : SimpleGraph (Fin n)} (w : Sym2 (Fin n) → ZMod 3)
    {u v x : Fin n} (h : G.Adj u v) (p : G.Walk v x) :
    walkWeight w (Walk.cons h p) = w s(u, v) + walkWeight w p := by
  simp [walkWeight, Walk.edges_cons]

lemma walkWeight_append {G : SimpleGraph (Fin n)} (w : Sym2 (Fin n) → ZMod 3)
    {u v x : Fin n} (p : G.Walk u v) (q : G.Walk v x) :
    walkWeight w (p.append q) = walkWeight w p + walkWeight w q := by
  simp [walkWeight, Walk.edges_append]

lemma walkWeight_reverse {G : SimpleGraph (Fin n)} (w : Sym2 (Fin n) → ZMod 3)
    {u v : Fin n} (p : G.Walk u v) :
    walkWeight w p.reverse = walkWeight w p := by
  simp [walkWeight, Walk.edges_reverse, List.map_reverse, List.sum_reverse]

lemma walkWeight_neg {G : SimpleGraph (Fin n)} (w : Sym2 (Fin n) → ZMod 3)
    {u v : Fin n} (p : G.Walk u v) :
    walkWeight (fun e => -w e) p = -walkWeight w p := by
  unfold walkWeight
  induction p.edges with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

lemma noZeroCycle_neg {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    (h : NoZeroCycle G w) : NoZeroCycle G (fun e => -w e) := by
  intro u c hc h0
  rw [walkWeight_neg, neg_eq_zero] at h0
  exact h u c hc h0

lemma mem_support_append_iff' {G : SimpleGraph (Fin n)} {u v x z : Fin n}
    {p : G.Walk u v} {q : G.Walk v x} :
    z ∈ (p.append q).support ↔ z ∈ p.support ∨ z ∈ q.support := by
  rw [Walk.support_append, List.mem_append]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_tail h)
  · rintro (h | h)
    · exact Or.inl h
    · have hq : q.support = v :: q.support.tail := by cases q <;> rfl
      rw [hq, List.mem_cons] at h
      rcases h with rfl | ht
      · exact Or.inl (Walk.end_mem_support p)
      · exact Or.inr ht

lemma inSet_nil {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {u : Fin n} (hu : u ∈ U) :
    InSet U (Walk.nil : G.Walk u u) := by
  intro z hz
  simp only [Walk.support_nil, List.mem_singleton] at hz
  exact hz ▸ hu

lemma inSet_cons {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {u v x : Fin n}
    {h : G.Adj u v} {p : G.Walk v x} (hu : u ∈ U) (hp : InSet U p) :
    InSet U (Walk.cons h p) := by
  intro z hz
  rw [Walk.support_cons, List.mem_cons] at hz
  rcases hz with rfl | hz
  · exact hu
  · exact hp z hz

lemma inSet_append {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {u v x : Fin n}
    {p : G.Walk u v} {q : G.Walk v x} (hp : InSet U p) (hq : InSet U q) :
    InSet U (p.append q) := by
  intro z hz
  rcases mem_support_append_iff'.mp hz with h | h
  · exact hp z h
  · exact hq z h

lemma inSet_reverse {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {u v : Fin n}
    {p : G.Walk u v} (hp : InSet U p) : InSet U p.reverse := by
  intro z hz
  rw [Walk.support_reverse, List.mem_reverse] at hz
  exact hp z hz

lemma inSet_mono {G : SimpleGraph (Fin n)} {U V : Finset (Fin n)} {u v : Fin n}
    {p : G.Walk u v} (hsub : U ⊆ V) (hp : InSet U p) : InSet V p :=
  fun z hz => hsub (hp z hz)

lemma exists_isPath_of_inSet {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {u v : Fin n}
    (p : G.Walk u v) (hp : InSet U p) : ∃ q : G.Walk u v, q.IsPath ∧ InSet U q :=
  ⟨p.bypass, p.bypass_isPath, fun z hz => hp z (Walk.support_bypass_subset_support p hz)⟩

lemma isPath_cons_of_notMem {G : SimpleGraph (Fin n)} {u v x : Fin n}
    {h : G.Adj u v} {p : G.Walk v x} (hp : p.IsPath) (hu : u ∉ p.support) :
    (Walk.cons h p).IsPath :=
  Walk.IsPath.cons hp hu

lemma isPath_append_of_inter {G : SimpleGraph (Fin n)} {u v x : Fin n}
    {p : G.Walk u v} {q : G.Walk v x} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ z ∈ p.support, z ∈ q.support → z = v) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  have hp_nd : p.support.Nodup := hp.support_nodup
  have hq_nd : q.support.Nodup := hq.support_nodup
  have hq_tail : q.support.tail.Nodup := hq_nd.tail
  refine List.nodup_append.mpr ⟨hp_nd, hq_tail, ?_⟩
  intro a ha b hb hab
  subst hab
  have hbv : a = v := hinter a ha (List.mem_of_mem_tail hb)
  subst hbv
  have hq_eq : q.support = a :: q.support.tail := by
    cases q <;> rfl
  rw [hq_eq, List.nodup_cons] at hq_nd
  exact hq_nd.1 hb

lemma isCycle_cons_append_edge {G : SimpleGraph (Fin n)} {v x y : Fin n}
    (hxy : x ≠ y) (hvx : G.Adj v x) (hyv : G.Adj y v)
    {p : G.Walk x y} (hp : p.IsPath) (hv : v ∉ p.support) :
    (Walk.cons hvx (p.append (Walk.cons hyv .nil))).IsCycle := by
  have hp1 : (Walk.cons hvx p).IsPath := hp.cons hv
  have hq1 : (Walk.cons hyv .nil).IsPath := by simp [hyv.ne]
  have hlen : 2 ≤ (Walk.cons hvx p).length := by
    have hpos : 1 ≤ p.length := by
      cases p with
      | nil => exact absurd rfl hxy
      | cons _ _ => simp
    simp only [Walk.length_cons]
    omega
  have hdj : (Walk.cons hvx p).support.tail.Disjoint (Walk.cons hyv .nil).support.tail := by
    apply List.disjoint_left.mpr
    intro z hz1 hz2
    have hzv : z = v := by simpa using hz2
    subst hzv
    exact hv (by simpa [Walk.support_cons] using hz1)
  have hcyc := hp1.isCycle_append hq1 hdj (Or.inl hlen)
  simpa [Walk.cons_append] using hcyc

lemma isCycle_of_two_paths {G : SimpleGraph (Fin n)} {x y : Fin n}
    {p : G.Walk x y} {q : G.Walk y x}
    (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ z ∈ p.support, z ∈ q.support → z = x ∨ z = y)
    (hlen : 2 ≤ p.length ∨ 2 ≤ q.length) : (p.append q).IsCycle := by
  have hdj : p.support.tail.Disjoint q.support.tail := by
    apply List.disjoint_left.mpr
    intro z hzp hzq
    have hzx : z ≠ x := by
      intro rfl
      have hnd := hp.support_nodup
      have hpe : p.support = z :: p.support.tail := by cases p <;> rfl
      rw [hpe, List.nodup_cons] at hnd
      exact hnd.1 hzp
    have hzy : z ≠ y := by
      intro rfl
      have hnd := hq.support_nodup
      have hqe : q.support = z :: q.support.tail := by cases q <;> rfl
      rw [hqe, List.nodup_cons] at hnd
      exact hnd.1 hzq
    rcases hinter z (List.mem_of_mem_tail hzp) (List.mem_of_mem_tail hzq) with rfl | rfl
    · exact hzx rfl
    · exact hzy rfl
  exact hp.isCycle_append hq hdj hlen

lemma walkWeight_cons_append_edge {G : SimpleGraph (Fin n)} (w : Sym2 (Fin n) → ZMod 3)
    {v x y : Fin n} (hvx : G.Adj v x) (hyv : G.Adj y v) (p : G.Walk x y) :
    walkWeight w (Walk.cons hvx (p.append (Walk.cons hyv .nil))) =
      w s(v, x) + walkWeight w p + w s(y, v) := by
  rw [walkWeight_cons, walkWeight_append, walkWeight_cons, walkWeight_nil]
  ring

lemma cauchy_davenport_zmod3 {a₁ a₂ b₁ b₂ : ZMod 3} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∀ t : ZMod 3, t = a₁ + b₁ ∨ t = a₁ + b₂ ∨ t = a₂ + b₁ ∨ t = a₂ + b₂ := by
  revert a₁ a₂ b₁ b₂ ha hb
  decide

lemma zmod3_two_add_distinct {a b₁ b₂ : ZMod 3} (hb : b₁ ≠ b₂) : a + b₁ ≠ a + b₂ :=
  fun h => hb (add_left_cancel h)

lemma zmod3_three_vals {a b : ZMod 3} (hab : a ≠ b) :
    ∃ c : ZMod 3, c ≠ a ∧ c ≠ b ∧ ∀ x : ZMod 3, x = a ∨ x = b ∨ x = c := by
  revert a b hab
  decide

noncomputable def compOf (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (u₀ : Fin n) : Finset (Fin n) :=
  U.filter (fun x => ∃ p : G.Walk u₀ x, InSet U p)

lemma mem_compOf_self {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {u₀ : Fin n} (hu : u₀ ∈ U) :
    u₀ ∈ compOf G U u₀ :=
  mem_filter.mpr ⟨hu, Walk.nil, inSet_nil hu⟩

lemma compOf_subset {G : SimpleGraph (Fin n)} (U : Finset (Fin n)) (u₀ : Fin n) :
    compOf G U u₀ ⊆ U :=
  filter_subset _ _

lemma compOf_closed {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {u₀ x y : Fin n}
    (hx : x ∈ compOf G U u₀) (hy : y ∈ U) (hxy : G.Adj x y) : y ∈ compOf G U u₀ := by
  obtain ⟨_, p, hp⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hy, p.append (Walk.cons hxy .nil), ?_⟩
  exact inSet_append hp (inSet_cons (hp _ (Walk.end_mem_support p)) (inSet_nil hy))

lemma compOf_isConnSet {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {u₀ : Fin n} (hu : u₀ ∈ U) :
    IsConnSet G (compOf G U u₀) := by
  refine ⟨⟨u₀, mem_compOf_self hu⟩, ?_⟩
  intro x hx y hy
  obtain ⟨_, px, hpx⟩ := mem_filter.mp hx
  obtain ⟨_, py, hpy⟩ := mem_filter.mp hy
  have hxy : InSet (compOf G U u₀) (px.reverse.append py) := by
    intro z hz
    have hzu : z ∈ U := inSet_append (inSet_reverse hpx) hpy z hz
    rcases mem_support_append_iff'.mp hz with h | h
    · rw [Walk.support_reverse, List.mem_reverse] at h
      refine mem_filter.mpr ⟨hzu, px.takeUntil z h, fun w hw => hpx w (Walk.support_takeUntil_subset_support px h hw)⟩
    · refine mem_filter.mpr ⟨hzu, py.takeUntil z h, fun w hw => hpy w (Walk.support_takeUntil_subset_support py h hw)⟩
  exact exists_isPath_of_inSet (px.reverse.append py) hxy

lemma compOf_no_edge_out {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {u₀ x y : Fin n}
    (hx : x ∈ compOf G U u₀) (hy : y ∈ U) (hny : y ∉ compOf G U u₀) : ¬ G.Adj x y :=
  fun hxy => hny (compOf_closed hx hy hxy)

lemma compOf_disjoint {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {u₀ u₁ : Fin n}
    (h1 : u₁ ∈ U) (hnot : u₁ ∉ compOf G U u₀) :
    Disjoint (compOf G U u₀) (compOf G U u₁) := by
  rw [Finset.disjoint_left]
  intro z hz0 hz1
  obtain ⟨_, p0, hp0⟩ := mem_filter.mp hz0
  obtain ⟨_, p1, hp1⟩ := mem_filter.mp hz1
  exact hnot (mem_filter.mpr ⟨h1, p0.append p1.reverse, inSet_append hp0 (inSet_reverse hp1)⟩)

lemma comp_erase_dichotomy {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {v u₀ : Fin n}
    (hconn : IsConnSet G U) (hv : v ∈ U) (hu₀ : u₀ ∈ U) (hadj : G.Adj v u₀) :
    let C := compOf G (U.erase v) u₀
    IsConnSet G C ∧ C ⊆ U.erase v ∧
      (∀ x ∈ C, ∀ y ∈ U.erase v, y ∉ C → ¬ G.Adj x y) ∧
      (C = U.erase v ∨
        ∃ u₁ ∈ U.erase v, u₁ ∉ C ∧ G.Adj v u₁ ∧
          let C₂ := compOf G (U.erase v) u₁
          IsConnSet G C₂ ∧ C₂ ⊆ U.erase v ∧ Disjoint C C₂ ∧
            ∀ x ∈ C, ∀ y ∈ C₂, ¬ G.Adj x y) := by
  intro C
  have hu0e : u₀ ∈ U.erase v := mem_erase.mpr ⟨hadj.ne.symm, hu₀⟩
  have hC_conn : IsConnSet G C := compOf_isConnSet hu0e
  have hC_sub : C ⊆ U.erase v := compOf_subset _ _
  have hC_no : ∀ x ∈ C, ∀ y ∈ U.erase v, y ∉ C → ¬ G.Adj x y :=
    fun x hx y hy hny => compOf_no_edge_out hx hy hny
  refine ⟨hC_conn, hC_sub, hC_no, ?_⟩
  by_cases heq : C = U.erase v
  · exact Or.inl heq
  · right
    have hssub : C ⊂ U.erase v := Finset.ssubset_iff_subset_ne.mpr ⟨hC_sub, heq⟩
    obtain ⟨w, hw_e, hw_not⟩ := Finset.exists_of_ssubset hssub
    obtain ⟨p, hp, hpin⟩ := hconn.2 v hv w (mem_of_mem_erase hw_e)
    have hwnv : w ≠ v := ne_of_mem_erase hw_e
    cases p with
    | nil => exact absurd rfl hwnv.symm
    | @cons _ u₁ _ hvu₁ q =>
      have hu1_in : u₁ ∈ U := hpin u₁ (by simp)
      have hu1_e : u₁ ∈ U.erase v := mem_erase.mpr ⟨hvu₁.ne.symm, hu1_in⟩
      have hq_erase : InSet (U.erase v) q := by
        intro z hz
        have hzu : z ∈ U := hpin z (by simp [hz])
        have hzv : z ≠ v := by
          intro rfl
          have hnd := hp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 hz
        exact mem_erase.mpr ⟨hzv, hzu⟩
      have hu1_notC : u₁ ∉ C := by
        intro hmem
        obtain ⟨_, p0, hp0⟩ := mem_filter.mp hmem
        exact hw_not (mem_filter.mpr ⟨hw_e, p0.append q, inSet_append hp0 hq_erase⟩)
      refine ⟨u₁, hu1_e, hu1_notC, hvu₁, compOf_isConnSet hu1_e, compOf_subset _ _,
        compOf_disjoint hu1_e hu1_notC, ?_⟩
      intro x hx y hy
      have hynot : y ∉ C := Finset.disjoint_left.mp (compOf_disjoint hu1_e hu1_notC).symm hy
      exact hC_no x hx y (compOf_subset _ _ hy) hynot

lemma degU_comp_add {G : SimpleGraph (Fin n)} {U C : Finset (Fin n)} {v x : Fin n}
    (hv : v ∈ U) (hsub : C ⊆ U.erase v)
    (hno : ∀ a ∈ C, ∀ b ∈ U.erase v, b ∉ C → ¬ G.Adj a b)
    (hx : x ∈ C) :
    degU G U x = degU G C x + if G.Adj v x then 1 else 0 := by
  unfold degU
  by_cases hvx : G.Adj v x
  · rw [if_pos hvx]
    have heq : U.filter (G.Adj x) = insert v (C.filter (G.Adj x)) := by
      ext y
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hyU, hxy⟩
        by_cases hyv : y = v
        · exact Or.inl hyv
        · right
          have hye : y ∈ U.erase v := mem_erase.mpr ⟨hyv, hyU⟩
          by_contra hnot
          have hnyc : y ∉ C := fun h => hnot ⟨h, hxy⟩
          exact hno x hx y hye hnyc hxy
      · rintro (rfl | ⟨hyC, hxy⟩)
        · exact ⟨hv, hvx.symm⟩
        · exact ⟨mem_of_mem_erase (hsub hyC), hxy⟩
    rw [heq, card_insert_of_notMem]
    simp only [mem_filter, not_and]
    intro hvC _
    exact (notMem_erase v U) (hsub hvC)
  · rw [if_neg hvx, add_zero]
    congr 1
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hyU, hxy⟩
      have hyv : y ≠ v := fun h => hvx (h ▸ hxy.symm)
      have hye : y ∈ U.erase v := mem_erase.mpr ⟨hyv, hyU⟩
      by_contra hnot
      exact hno x hx y hye (fun h => hnot ⟨h, hxy⟩) hxy
    · rintro ⟨hyC, hxy⟩
      exact ⟨mem_of_mem_erase (hsub hyC), hxy⟩

lemma degU_erase_eq {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {v x : Fin n}
    (hv : v ∈ U) (hx : x ∈ U.erase v) :
    degU G U x = degU G (U.erase v) x + if G.Adj v x then 1 else 0 :=
  degU_comp_add hv (Finset.Subset.refl _) (fun _ _ _ hb hnb => (hnb hb).elim) hx

lemma not_isTwoConn_split {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (hconn : IsConnSet G U) (hcard : 3 ≤ U.card) (hnot : ¬ IsTwoConn G U) :
    ∃ w₀ ∈ U, ∃ C₁ C₂ : Finset (Fin n),
      IsConnSet G C₁ ∧ IsConnSet G C₂ ∧ C₁ ⊆ U.erase w₀ ∧ C₂ ⊆ U.erase w₀ ∧
      Disjoint C₁ C₂ ∧ (∀ x ∈ C₁, ∀ y ∈ U.erase w₀, y ∉ C₁ → ¬ G.Adj x y) ∧
      (∀ x ∈ C₂, ∀ y ∈ U.erase w₀, y ∉ C₂ → ¬ G.Adj x y) ∧
      (∃ u₁ ∈ C₁, G.Adj w₀ u₁) ∧ (∃ u₂ ∈ C₂, G.Adj w₀ u₂) := by
  unfold IsTwoConn at hnot
  push Not at hnot
  obtain ⟨w₀, hw₀, hdis⟩ := hnot
  have hne_er : (U.erase w₀).Nonempty := card_pos.mp (by rw [card_erase_of_mem hw₀]; omega)
  obtain ⟨a, ha⟩ := hne_er
  obtain ⟨p, hp, hpin⟩ := hconn.2 w₀ hw₀ a (mem_of_mem_erase ha)
  cases p with
  | nil => exact absurd rfl (ne_of_mem_erase ha).symm
  | @cons _ u₀ _ hw₀u₀ _ =>
    have hu₀ : u₀ ∈ U := hpin u₀ (by simp)
    obtain ⟨hC1_conn, hC1_sub, hC1_no, hor⟩ := comp_erase_dichotomy hconn hw₀ hu₀ hw₀u₀
    rcases hor with heq | ⟨u₁, hu₁e, hu₁not, hw₀u₁, hC2_conn, hC2_sub, hdj, _⟩
    · exfalso; exact hdis (heq ▸ hC1_conn)
    · refine ⟨w₀, hw₀, compOf G (U.erase w₀) u₀, compOf G (U.erase w₀) u₁,
        hC1_conn, hC2_conn, hC1_sub, hC2_sub, hdj, hC1_no,
        fun x hx y hy hny => compOf_no_edge_out hx hy hny,
        ⟨u₀, mem_compOf_self (mem_erase.mpr ⟨hw₀u₀.ne.symm, hu₀⟩), hw₀u₀⟩,
        ⟨u₁, mem_compOf_self hu₁e, hw₀u₁⟩⟩

end GraphTools

/-! ### Section 3: Generic Finite Graph Witness Verifier & Soundness -/

section WitnessVerifier

private lemma nat_beq_true {a b : Nat} : Nat.beq a b = true ↔ a = b := by simp [Nat.beq_eq]
private lemma nat_beq_false {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h hab; rw [hab] at h; simp [Nat.beq_refl] at h
  · intro hne
    cases h : Nat.beq a b
    · rfl
    · exact absurd (nat_beq_true.mp h) hne

private lemma not_mem_of_contains_false {a : Nat} :
    ∀ {L : List Nat}, L.contains a = false → a ∉ L
  | [], _ => List.not_mem_nil
  | b :: rest, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact h.1 rfl
    · exact not_mem_of_contains_false h.2 hmem'

inductive Wit where
  | Z (vs : List Nat)
  | B (x y : Nat)
  | C2 (x y : Nat) (p1 p2 : List Nat)
  | C3 (x y : Nat) (p0 p1 p2 : List Nat)
  | P2 (x : Nat) (p1 p2 : List Nat)

inductive T4 (α : Type) where
  | L (a : α)
  | N (c0 c1 c2 c3 : T4 α)

def T4.step {α : Type} : T4 α → Nat → T4 α
  | .L a, _ => .L a
  | .N c0 c1 c2 c3, i => match i with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3

def T4.val {α : Type} [Inhabited α] : T4 α → α
  | .L a => a
  | .N c0 _ _ _ => c0.val

def T4.all {α : Type} (p : α → Bool) : T4 α → Bool
  | .L a => p a
  | .N c0 c1 c2 c3 => c0.all p && c1.all p && c2.all p && c3.all p

def T4.get3 {α : Type} [Inhabited α] (t : T4 α) (k : Nat) : α :=
  (((t.step (k / 16)).step ((k / 4) % 4)).step (k % 4)).val

def T4.get4 {α : Type} [Inhabited α] (t : T4 α) (p0 p1 p2 p3 : Nat) : α :=
  ((((t.step p0).step p1).step p2).step p3).val

def T4.get5 {α : Type} [Inhabited α] (t : T4 α) (p0 p1 p2 p3 p4 : Nat) : α :=
  (((((t.step p0).step p1).step p2).step p3).step p4).val

instance : Inhabited Wit := ⟨.B 0 0⟩

lemma T4.all_step {α : Type} {p : α → Bool} {t : T4 α} (h : t.all p = true) (i : Nat) :
    (t.step i).all p = true := by
  cases t with
  | L a => exact h
  | N c0 c1 c2 c3 =>
    simp only [T4.all, Bool.and_eq_true] at h
    rcases i with _ | _ | _ | i <;> simp [T4.step, h]

lemma T4.all_val {α : Type} [Inhabited α] {p : α → Bool} {t : T4 α} (h : t.all p = true) :
    p t.val = true := by
  induction t with
  | L a => exact h
  | N c0 c1 c2 c3 ih0 _ _ _ =>
    simp only [T4.all, Bool.and_eq_true] at h
    exact ih0 h.1.1.1

lemma T4.all_get3 {α : Type} [Inhabited α] {p : α → Bool} {t : T4 α} (h : t.all p = true) (k : Nat) :
    p (t.get3 k) = true :=
  T4.all_val (T4.all_step (T4.all_step (T4.all_step h _) _) _)

def all3 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2
def all4 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2 && f 3

lemma all3_true {f : Nat → Bool} (h : all3 f = true) {x : Nat} (hx : x < 3) : f x = true := by
  simp only [all3, Bool.and_eq_true] at h
  rcases x with _ | _ | _ | x
  · exact h.1.1
  · exact h.1.2
  · exact h.2
  · omega

lemma all4_true {f : Nat → Bool} (h : all4 f = true) {x : Nat} (hx : x < 4) : f x = true := by
  simp only [all4, Bool.and_eq_true] at h
  rcases x with _ | _ | _ | _ | x
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2
  · omega

def listNodupNat : List Nat → Bool
  | [] => true
  | a :: rest => !rest.contains a && listNodupNat rest

lemma listNodupNat_sound : ∀ {L : List Nat}, listNodupNat L = true → L.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    simp only [listNodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨not_mem_of_contains_false h.1, listNodupNat_sound h.2⟩

def listLast : List Nat → Nat
  | [] => 0
  | [a] => a
  | _ :: rest => listLast rest

def pathWF (k : Nat) (p : List Nat) (s t : Nat) : Bool :=
  match p with
  | a :: b :: rest =>
    Nat.beq a s && Nat.beq (listLast (b :: rest)) t &&
      listNodupNat (a :: b :: rest) && (a :: b :: rest).all (fun x => Nat.blt x k)
  | _ => false

def witWF (k v : Nat) : Wit → Bool
  | .Z vs => match vs with
    | _ :: _ :: _ :: _ => listNodupNat vs && vs.all (fun x => Nat.blt x k)
    | _ => false
  | .B x y => Nat.blt x k && Nat.blt y k && !Nat.beq x y
  | .C2 x y p1 p2 => Nat.blt x k && Nat.blt y k && !Nat.beq x y && pathWF k p1 x y && pathWF k p2 x y
  | .C3 x y p0 p1 p2 => Nat.blt x k && Nat.blt y k && !Nat.beq x y &&
      pathWF k p0 x y && pathWF k p1 x y && pathWF k p2 x y
  | .P2 x p1 p2 => Nat.blt x k && !Nat.beq x v && pathWF k p1 v x && pathWF k p2 v x

def witNoP2 : Wit → Bool
  | .P2 _ _ _ => false
  | _ => true

def witWFNoP2 (k v : Nat) (w : Wit) : Bool := witWF k v w && witNoP2 w

def edgesSum (adj : Nat → Nat → Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | [_], acc => some acc
  | a :: b :: rest, acc =>
    let e := adj a b
    if Nat.beq e 0 then none
    else edgesSum adj (b :: rest) ((acc + (e - 1)) % 3)

lemma edgesSum_lt_three {adj : Nat → Nat → Nat} :
    ∀ {L : List Nat} {acc res : Nat}, acc < 3 → edgesSum adj L acc = some res → res < 3
  | [], _, _, _, h => by cases h
  | [_], _, _, ha, h => by simp only [edgesSum, Option.some.injEq] at h; omega
  | a :: b :: rest, acc, res, _, h => by
    simp only [edgesSum] at h
    by_cases h0 : Nat.beq (adj a b) 0 = true
    · rw [if_pos h0] at h; cases h
    · rw [if_neg h0] at h
      exact edgesSum_lt_three (Nat.mod_lt _ (by omega)) h

def fastCheck (adj : Nat → Nat → Nat) (m : Nat → Nat) : Wit → Bool
  | .Z vs => match vs with
    | a :: _ => match edgesSum adj (vs ++ [a]) 0 with | some 0 => true | _ => false
    | [] => false
  | .B x y => Nat.ble 3 (m x) && Nat.ble 3 (m y)
  | .C2 x y p1 p2 =>
    Nat.ble 2 (m x) && Nat.ble 2 (m y) &&
    match edgesSum adj p1 0, edgesSum adj p2 0 with
    | some w1, some w2 => !Nat.beq w1 w2
    | _, _ => false
  | .C3 x y p0 p1 p2 =>
    Nat.ble 1 (m x) && Nat.ble 1 (m y) &&
    match edgesSum adj p0 0, edgesSum adj p1 0, edgesSum adj p2 0 with
    | some 0, some 1, some 2 => true
    | _, _, _ => false
  | .P2 x p1 p2 =>
    Nat.ble 1 (m x) &&
    match edgesSum adj p1 0, edgesSum adj p2 0 with
    | some w1, some w2 => !Nat.beq w1 w2
    | _, _ => false

def usesTail (tA tB : Nat) : List Nat → Prop
  | a :: b :: rest => (a = tA ∧ b = tB) ∨ (a = tB ∧ b = tA) ∨ usesTail tA tB (b :: rest)
  | _ => False

lemma usesTail_mem {tA tB : Nat} : ∀ {L : List Nat}, usesTail tA tB L → tA ∈ L ∧ tB ∈ L
  | [], h => h.elim
  | [_], h => h.elim
  | a :: b :: rest, h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · obtain ⟨hA, hB⟩ := usesTail_mem h
      exact ⟨List.mem_cons_of_mem _ hA, List.mem_cons_of_mem _ hB⟩

lemma listLast_mem : ∀ {a : Nat} {L : List Nat}, listLast (a :: L) ∈ a :: L
  | a, [] => by simp [listLast]
  | a, b :: rest => by
    change listLast (b :: rest) ∈ a :: b :: rest
    exact List.mem_cons_of_mem a listLast_mem

lemma not_usesTail_ends {a b c : Nat} {rest : List Nat}
    (hnd : (a :: b :: c :: rest).Nodup) :
    ¬ usesTail a (listLast (b :: c :: rest)) (a :: b :: c :: rest) := by
  intro h
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_cons.mp h1.2
  have hlast_mem : listLast (b :: c :: rest) ∈ c :: rest := by
    change listLast (c :: rest) ∈ c :: rest
    exact listLast_mem
  rcases h with ⟨_, hbl⟩ | ⟨hal, _⟩ | ht
  · exact h2.1 (hbl ▸ hlast_mem)
  · exact h1.1 (List.mem_cons_of_mem b (hal ▸ hlast_mem))
  · exact h1.1 (usesTail_mem ht).1

lemma edgesSum_append_singleton {adj : Nat → Nat → Nat} :
    ∀ (a : Nat) (L : List Nat) (x acc res : Nat),
      edgesSum adj ((a :: L) ++ [x]) acc = some res →
      ∃ mid : Nat, edgesSum adj (a :: L) acc = some mid ∧
        adj (listLast (a :: L)) x ≠ 0 ∧
        res = (mid + (adj (listLast (a :: L)) x - 1)) % 3
  | a, [], x, acc, res, h => by
    simp only [List.cons_append, List.nil_append, edgesSum, listLast] at h ⊢
    by_cases h0 : Nat.beq (adj a x) 0 = true
    · rw [if_pos h0] at h; cases h
    · rw [if_neg h0] at h
      simp only [Option.some.injEq] at h
      exact ⟨acc, rfl, fun hax => h0 (nat_beq_true.mpr hax), h.symm⟩
  | a, b :: rest, x, acc, res, h => by
    simp only [List.cons_append, edgesSum] at h ⊢
    by_cases h0 : Nat.beq (adj a b) 0 = true
    · rw [if_pos h0] at h; cases h
    · rw [if_neg h0] at h
      rw [if_neg h0]
      exact edgesSum_append_singleton b rest x _ res h

structure EdgeRealizer {n k : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3)
    (U : Finset (Fin n)) (f : Fin k → Fin n) (adj : Nat → Nat → Nat) where
  inj : Function.Injective f
  mem : ∀ i : Fin k, f i ∈ U
  tA : Fin k
  tB : Fin k
  tInt : Finset (Fin n)
  tInt_disj : ∀ z ∈ tInt, ∀ i : Fin k, z ≠ f i
  step : ∀ (a b : Fin k), adj a.val b.val ≠ 0 →
    ∃ p : G.Walk (f a) (f b), p.IsPath ∧ InSet U p ∧
      walkWeight w p = ((adj a.val b.val - 1 : Nat) : ZMod 3) ∧
      (∀ z ∈ p.support, z ≠ f a → z ≠ f b →
        ((a = tA ∧ b = tB) ∨ (a = tB ∧ b = tA)) ∧ z ∈ tInt)

def EdgeRealizer.ofDirect {n k : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {f : Fin k → Fin n} {adj : Nat → Nat → Nat}
    (hk : 0 < k) (inj : Function.Injective f) (mem : ∀ i : Fin k, f i ∈ U)
    (hadj : ∀ (a b : Fin k), adj a.val b.val ≠ 0 →
      G.Adj (f a) (f b) ∧ w s(f a, f b) = ((adj a.val b.val - 1 : Nat) : ZMod 3)) :
    EdgeRealizer G w U f adj where
  inj := inj
  mem := mem
  tA := ⟨0, hk⟩
  tB := ⟨0, hk⟩
  tInt := ∅
  tInt_disj := fun _ hz => (Finset.notMem_empty _ hz).elim
  step := fun a b hne => by
    obtain ⟨h, hw⟩ := hadj a b hne
    refine ⟨Walk.cons h .nil, by simp [h.ne], inSet_cons (mem a) (inSet_nil (mem b)), ?_, ?_⟩
    · simp [walkWeight_cons, walkWeight_nil, hw]
    · intro z hz hza hzb
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact (hza rfl).elim
      · exact (hzb rfl).elim

lemma edgesSum_lift {n k : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {f : Fin k → Fin n} {adj : Nat → Nat → Nat}
    (R : EdgeRealizer G w U f adj) :
    ∀ (a : Nat) (rest : List Nat) (ha : a < k),
      (∀ x ∈ a :: rest, x < k) → (a :: rest).Nodup →
      ∀ (acc res : Nat), acc < 3 →
      edgesSum adj (a :: rest) acc = some res →
      ∃ (hl : listLast (a :: rest) < k) (p : G.Walk (f ⟨a, ha⟩) (f ⟨listLast (a :: rest), hl⟩)),
        p.IsPath ∧ InSet U p ∧
        ((acc : ZMod 3) + walkWeight w p) = ((res : Nat) : ZMod 3) ∧
        (∀ x ∈ a :: rest, ∃ hx : x < k, f ⟨x, hx⟩ ∈ p.support) ∧
        (∀ z ∈ p.support,
          (∃ (i : Fin k), i.val ∈ a :: rest ∧ z = f i) ∨
          (z ∈ R.tInt ∧ usesTail R.tA.val R.tB.val (a :: rest)))
  | a, [], ha, _, _, acc, res, _, h => by
    simp only [edgesSum, Option.some.injEq] at h
    subst h
    refine ⟨ha, Walk.nil, Walk.IsPath.nil, inSet_nil (R.mem _), ?_, ?_, ?_⟩
    · change (acc : ZMod 3) + walkWeight w (Walk.nil : G.Walk (f ⟨a, ha⟩) (f ⟨a, ha⟩)) = (acc : ZMod 3)
      rw [walkWeight_nil, add_zero]
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨ha, Walk.start_mem_support _⟩
    · intro z hz
      exact Or.inl ⟨⟨a, ha⟩, List.mem_singleton.mpr rfl, List.mem_singleton.mp hz⟩
  | a, b :: rest, ha, hall, hnd, acc, res, _, h => by
    simp only [edgesSum] at h
    by_cases h0 : Nat.beq (adj a b) 0 = true
    · rw [if_pos h0] at h; cases h
    · rw [if_neg h0] at h
      have hne : adj a b ≠ 0 := fun hab => h0 (nat_beq_true.mpr hab)
      have hb : b < k := hall b (by simp)
      have hall' : ∀ x ∈ b :: rest, x < k := fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hnd_split := List.nodup_cons.mp hnd
      have ha_not : a ∉ b :: rest := hnd_split.1
      have hnd' : (b :: rest).Nodup := hnd_split.2
      obtain ⟨hl, q, hq_path, hq_in, hq_wt, hq_cov, hq_sup⟩ :=
        edgesSum_lift R b rest hb hall' hnd' ((acc + (adj a b - 1)) % 3) res (Nat.mod_lt _ (by omega)) h
      obtain ⟨s, hs_path, hs_in, hs_wt, hs_sup⟩ := R.step ⟨a, ha⟩ ⟨b, hb⟩ hne
      have hinter : ∀ z ∈ s.support, z ∈ q.support → z = f ⟨b, hb⟩ := by
        intro z hzs hzq
        by_contra hzb
        by_cases hza : z = f ⟨a, ha⟩
        · subst hza
          rcases hq_sup _ hzq with ⟨i, hi_mem, hi_eq⟩ | ⟨hint, _⟩
          · have : (⟨a, ha⟩ : Fin k) = i := R.inj hi_eq
            subst this
            exact ha_not hi_mem
          · exact R.tInt_disj _ hint ⟨a, ha⟩ rfl
        · obtain ⟨ht_ab, hz_int⟩ := hs_sup z hzs hza hzb
          rcases hq_sup z hzq with ⟨i, _, hi_eq⟩ | ⟨_, ht_q⟩
          · exact R.tInt_disj z hz_int i hi_eq
          · obtain ⟨hA_mem, hB_mem⟩ := usesTail_mem ht_q
            rcases ht_ab with ⟨h1, _⟩ | ⟨h1, _⟩
            · have h1' : a = R.tA.val := congrArg Fin.val h1
              exact ha_not (h1' ▸ hA_mem)
            · have h1' : a = R.tB.val := congrArg Fin.val h1
              exact ha_not (h1' ▸ hB_mem)
      have hwt_sq : (acc : ZMod 3) + walkWeight w (s.append q) = ((res : Nat) : ZMod 3) := by
        rw [walkWeight_append, hs_wt, ← add_assoc, ← hq_wt]
        congr 1
        have hmod : (((acc + (adj a b - 1)) % 3 : Nat) : ZMod 3) =
            ((acc + (adj a b - 1) : Nat) : ZMod 3) := by
          rw [ZMod.natCast_mod]
        rw [hmod, Nat.cast_add]
      refine ⟨hl, s.append q, isPath_append_of_inter hs_path hq_path hinter,
        inSet_append hs_in hq_in, hwt_sq, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨ha, mem_support_append_iff'.mpr (Or.inl (Walk.start_mem_support s))⟩
        · obtain ⟨hxk, hxmem⟩ := hq_cov x hx'
          exact ⟨hxk, mem_support_append_iff'.mpr (Or.inr hxmem)⟩
      · intro z hz
        rcases mem_support_append_iff'.mp hz with hzs | hzq
        · by_cases hza : z = f ⟨a, ha⟩
          · exact Or.inl ⟨⟨a, ha⟩, by simp, hza⟩
          · by_cases hzb : z = f ⟨b, hb⟩
            · exact Or.inl ⟨⟨b, hb⟩, by simp, hzb⟩
            · obtain ⟨ht_ab, hz_int⟩ := hs_sup z hzs hza hzb
              refine Or.inr ⟨hz_int, ?_⟩
              rcases ht_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
              · exact Or.inr (Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)
        · rcases hq_sup z hzq with ⟨i, hi_mem, hi_eq⟩ | ⟨hz_int, ht_q⟩
          · exact Or.inl ⟨i, List.mem_cons_of_mem _ hi_mem, hi_eq⟩
          · exact Or.inr ⟨hz_int, Or.inr (Or.inr ht_q)⟩

lemma lift_pathWF {n k : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {f : Fin k → Fin n} {adj : Nat → Nat → Nat}
    (R : EdgeRealizer G w U f adj) {pL : List Nat} {s t res : Nat}
    (hs : s < k) (ht : t < k)
    (hwf : pathWF k pL s t = true) (hsum : edgesSum adj pL 0 = some res) :
    ∃ p : G.Walk (f ⟨s, hs⟩) (f ⟨t, ht⟩), p.IsPath ∧ InSet U p ∧
      walkWeight w p = ((res : Nat) : ZMod 3) := by
  cases pL with
  | nil => simp [pathWF] at hwf
  | cons a tail =>
    cases tail with
    | nil => simp [pathWF] at hwf
    | cons b rest =>
      simp only [pathWF, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hwf
      obtain ⟨⟨⟨has_b, hlt_b⟩, hnd_b⟩, hall⟩ := hwf
      have has : a = s := nat_beq_true.mp has_b
      have hlt : listLast (b :: rest) = t := nat_beq_true.mp hlt_b
      have hnd := listNodupNat_sound hnd_b
      have ha : a < k := hall a (by simp)
      obtain ⟨hl, p, hp_path, hp_in, hp_wt, _, _⟩ :=
        edgesSum_lift R a (b :: rest) ha hall hnd 0 res (by omega) hsum
      have hfa : (⟨a, ha⟩ : Fin k) = ⟨s, hs⟩ := Fin.ext has
      have hfl : (⟨listLast (a :: b :: rest), hl⟩ : Fin k) = ⟨t, ht⟩ := Fin.ext hlt
      simp only [Nat.cast_zero, zero_add] at hp_wt
      refine ⟨p.copy (congrArg f hfa) (congrArg f hfl), by simpa using hp_path, ?_, ?_⟩
      · intro z hz
        exact hp_in z (by simpa [Walk.support_copy] using hz)
      · simpa [walkWeight, Walk.edges_copy] using hp_wt

lemma lift_cycleWF {n k : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {f : Fin k → Fin n} {adj : Nat → Nat → Nat}
    (R : EdgeRealizer G w U f adj) {vs : List Nat}
    (hwf : witWF k 0 (.Z vs) = true) (hchk : fastCheck adj (fun _ => 0) (.Z vs) = true) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ walkWeight w c = 0 := by
  cases vs with
  | nil => simp [witWF] at hwf
  | cons a t1 =>
    cases t1 with
    | nil => simp [witWF] at hwf
    | cons b t2 =>
      cases t2 with
      | nil => simp [witWF] at hwf
      | cons c rest =>
        simp only [witWF, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hwf
        have hnd := listNodupNat_sound hwf.1
        have hall := hwf.2
        simp only [fastCheck] at hchk
        cases hsum : edgesSum adj ((a :: b :: c :: rest) ++ [a]) 0 with
        | none => rw [hsum] at hchk; simp at hchk
        | some res =>
          rw [hsum] at hchk
          have hres0 : res = 0 := by
            cases res with
            | zero => rfl
            | succ r => simp at hchk
          subst hres0
          obtain ⟨mid, hmid, hne_last, hmod0⟩ :=
            edgesSum_append_singleton a (b :: c :: rest) a 0 0 hsum
          have ha : a < k := hall a (by simp)
          obtain ⟨hl, p, hp_path, hp_in, hp_wt, hp_cov, hp_sup⟩ :=
            edgesSum_lift R a (b :: c :: rest) ha hall hnd 0 mid (by omega) hmid
          obtain ⟨q, hq_path, hq_in, hq_wt, hq_sup⟩ := R.step ⟨listLast (a :: b :: c :: rest), hl⟩ ⟨a, ha⟩ hne_last
          have hlast_ne_a : (⟨listLast (a :: b :: c :: rest), hl⟩ : Fin k) ≠ ⟨a, ha⟩ := by
            intro heq
            have h1 := List.nodup_cons.mp hnd
            have hmem : listLast (b :: c :: rest) ∈ b :: c :: rest := listLast_mem
            have hval : listLast (b :: c :: rest) = a := congrArg Fin.val heq
            exact h1.1 (hval ▸ hmem)
          have hfa_ne_fl : f ⟨a, ha⟩ ≠ f ⟨listLast (a :: b :: c :: rest), hl⟩ :=
            fun h => hlast_ne_a (R.inj h).symm
          have hlen_p : 2 ≤ p.length := by
            have hb_mem : b ∈ a :: b :: c :: rest := by simp
            obtain ⟨hb_lt, hfb_sup⟩ := hp_cov b hb_mem
            have h1 := List.nodup_cons.mp hnd
            have h2 := List.nodup_cons.mp h1.2
            have hba : f ⟨b, hb_lt⟩ ≠ f ⟨a, ha⟩ := fun h =>
              h1.1 (by have : b = a := congrArg Fin.val (R.inj h); subst this; simp)
            have hbl : f ⟨b, hb_lt⟩ ≠ f ⟨listLast (a :: b :: c :: rest), hl⟩ := fun h => by
              have hv : b = listLast (c :: rest) := congrArg Fin.val (R.inj h)
              have hmem : listLast (c :: rest) ∈ c :: rest := listLast_mem
              exact h2.1 (hv ▸ hmem)
            have h3 : 3 ≤ p.support.length := by
              have hsub : ({f ⟨a, ha⟩, f ⟨b, hb_lt⟩, f ⟨listLast (a :: b :: c :: rest), hl⟩} : Finset (Fin n)) ⊆
                  p.support.toFinset := by
                intro x hx
                simp only [mem_insert, mem_singleton, List.mem_toFinset] at hx ⊢
                rcases hx with rfl | rfl | rfl
                · exact Walk.start_mem_support p
                · exact hfb_sup
                · exact Walk.end_mem_support p
              have hcard3 : ({f ⟨a, ha⟩, f ⟨b, hb_lt⟩, f ⟨listLast (a :: b :: c :: rest), hl⟩} : Finset (Fin n)).card = 3 := by
                rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
                · simp [hbl]
                · simp [hba.symm, hfa_ne_fl]
              have hle := card_le_card hsub
              rw [hcard3, List.toFinset_card_of_nodup hp_path.support_nodup] at hle
              exact hle
            rw [Walk.length_support] at h3
            omega
          have hinter : ∀ z ∈ p.support, z ∈ q.support →
              z = f ⟨a, ha⟩ ∨ z = f ⟨listLast (a :: b :: c :: rest), hl⟩ := by
            intro z hzp hzq
            by_contra hneither
            push Not at hneither
            obtain ⟨hza, hzl⟩ := hneither
            obtain ⟨ht_la, hz_int⟩ := hq_sup z hzq hzl hza
            rcases hp_sup z hzp with ⟨i, _, hi_eq⟩ | ⟨_, ht_p⟩
            · exact R.tInt_disj z hz_int i hi_eq
            · have hnot := not_usesTail_ends hnd
              rcases ht_la with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hsym : ∀ {x y : Nat} {L : List Nat}, usesTail x y L → usesTail y x L := by
                  intro x y L
                  induction L with
                  | nil => exact id
                  | cons u L ih =>
                    cases L with
                    | nil => exact id
                    | cons v L' =>
                      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h)
                      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                      · exact Or.inl ⟨rfl, rfl⟩
                      · exact Or.inr (Or.inr (ih h))
                have ht_swap := hsym ht_p
                rw [← congrArg Fin.val h2, ← congrArg Fin.val h1] at ht_swap
                exact hnot ht_swap
              · rw [← congrArg Fin.val h1, ← congrArg Fin.val h2] at ht_p
                exact hnot ht_p
          refine ⟨f ⟨a, ha⟩, p.append q, isCycle_of_two_paths hp_path hq_path hinter (Or.inl hlen_p), ?_⟩
          simp only [Nat.cast_zero, zero_add] at hp_wt
          rw [walkWeight_append, hp_wt, hq_wt]
          have hcast : ((mid : Nat) : ZMod 3) + ((adj (listLast (a :: b :: c :: rest)) a - 1 : Nat) : ZMod 3) =
              (((mid + (adj (listLast (a :: b :: c :: rest)) a - 1)) % 3 : Nat) : ZMod 3) := by
            rw [ZMod.natCast_mod, Nat.cast_add]
          rw [hcast, ← hmod0]
          rfl

end WitnessVerifier


/-! ### Section 5: Kernel-verified finite witness tables (31 compact pools) -/

section FiniteTables

def adjDiamond (c : Nat) (i j : Nat) : Nat :=
  if (Nat.beq i 2 && Nat.beq j 3) || (Nat.beq i 3 && Nat.beq j 2) then 1
  else if (Nat.blt i 2 && (Nat.beq j 2 || Nat.beq j 3)) ||
          (Nat.blt j 2 && (Nat.beq i 2 || Nat.beq i 3)) then c + 1
  else 0

def adjK4 (i j : Nat) : Nat :=
  if Nat.beq i j || Nat.ble 4 i || Nat.ble 4 j then 0
  else if (Nat.beq i 0 && Nat.beq j 2) || (Nat.beq i 2 && Nat.beq j 0) ||
          (Nat.beq i 1 && Nat.beq j 3) || (Nat.beq i 3 && Nat.beq j 1) then 1
  else 2

def adjK23p (i j : Nat) : Nat :=
  if (Nat.beq i 0 && (Nat.beq j 1 || Nat.beq j 2)) ||
     (Nat.beq j 0 && (Nat.beq i 1 || Nat.beq i 2)) ||
     (Nat.beq i 3 && Nat.beq j 4) || (Nat.beq i 4 && Nat.beq j 3) then 1
  else if ((Nat.beq i 1 || Nat.beq i 2) && (Nat.beq j 3 || Nat.beq j 4)) ||
          ((Nat.beq j 1 || Nat.beq j 2) && (Nat.beq i 3 || Nat.beq i 4)) then 2
  else 0

def degDiamond (i : Nat) : Nat := if Nat.blt i 2 then 2 else 3
def degK4 (_ : Nat) : Nat := 3
def degK23p (i : Nat) : Nat := if Nat.beq i 0 then 2 else 3

def nz (x : Nat) : Nat := if Nat.beq x 0 then 0 else 1

def patGet4 (p0 p1 p2 p3 : Nat) (i : Nat) : Nat :=
  match i with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => 0

def patGet5 (p0 p1 p2 p3 p4 : Nat) (i : Nat) : Nat :=
  match i with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4 | _ => 0

def adjAddV4 (base : Nat → Nat → Nat) (p0 p1 p2 p3 : Nat) (i j : Nat) : Nat :=
  if Nat.blt i 4 && Nat.blt j 4 then base i j
  else if Nat.beq i 4 then patGet4 p0 p1 p2 p3 j
  else if Nat.beq j 4 then patGet4 p0 p1 p2 p3 i
  else 0

def adjAddV5 (base : Nat → Nat → Nat) (p0 p1 p2 p3 p4 : Nat) (i j : Nat) : Nat :=
  if Nat.blt i 5 && Nat.blt j 5 then base i j
  else if Nat.beq i 5 then patGet5 p0 p1 p2 p3 p4 j
  else if Nat.beq j 5 then patGet5 p0 p1 p2 p3 p4 i
  else 0

def mCut4 (deg : Nat → Nat) (p0 p1 p2 p3 : Nat) (i : Nat) : Nat :=
  if Nat.blt i 4 then 4 - deg i - nz (patGet4 p0 p1 p2 p3 i) else 0

def mSin4 (deg : Nat → Nat) (p0 p1 p2 p3 : Nat) (i : Nat) : Nat :=
  let mc := mCut4 deg p0 p1 p2 p3
  if Nat.blt i 4 then mc i
  else max (4 - (nz p0 + nz p1 + nz p2 + nz p3))
           (max (max (mc 0) (mc 1)) (max (mc 2) (mc 3)))

def mD3_4 (deg : Nat → Nat) (p0 p1 p2 p3 : Nat) (i : Nat) : Nat :=
  if Nat.blt i 4 then mCut4 deg p0 p1 p2 p3 i else if Nat.beq i 4 then 1 else 0

def mCut5 (deg : Nat → Nat) (p0 p1 p2 p3 p4 : Nat) (i : Nat) : Nat :=
  if Nat.blt i 5 then 4 - deg i - nz (patGet5 p0 p1 p2 p3 p4 i) else 0

def mSin5 (deg : Nat → Nat) (p0 p1 p2 p3 p4 : Nat) (i : Nat) : Nat :=
  let mc := mCut5 deg p0 p1 p2 p3 p4
  if Nat.blt i 5 then mc i
  else max (4 - (nz p0 + nz p1 + nz p2 + nz p3 + nz p4))
           (max (max (mc 0) (mc 1)) (max (max (mc 2) (mc 3)) (mc 4)))

def mD3_5 (deg : Nat → Nat) (p0 p1 p2 p3 p4 : Nat) (i : Nat) : Nat :=
  if Nat.blt i 5 then mCut5 deg p0 p1 p2 p3 p4 i else if Nat.beq i 5 then 1 else 0

def mPend4 (deg : Nat → Nat) (p0 p1 p2 p3 : Nat) (mv : Nat) (i : Nat) : Nat :=
  if Nat.blt i 4 then 4 - (deg i + if Nat.beq i 0 then 1 else 0) - nz (patGet4 p0 p1 p2 p3 i)
  else if Nat.beq i 4 then mv else 0

def mPend5 (deg : Nat → Nat) (p0 p1 p2 p3 p4 : Nat) (mv : Nat) (i : Nat) : Nat :=
  if Nat.blt i 5 then 4 - (deg i + if Nat.beq i 0 then 1 else 0) - nz (patGet5 p0 p1 p2 p3 p4 i)
  else if Nat.beq i 5 then mv else 0

def adjL1_4 (base : Nat → Nat → Nat) (p0 p1 p2 p3 er ev : Nat) (i j : Nat) : Nat :=
  if Nat.blt i 4 && Nat.blt j 4 then base i j
  else if (Nat.beq i 0 && Nat.beq j 4) || (Nat.beq i 4 && Nat.beq j 0) then er
  else if (Nat.beq i 4 && Nat.beq j 5) || (Nat.beq i 5 && Nat.beq j 4) then ev
  else if Nat.beq i 5 && Nat.blt j 4 then patGet4 p0 p1 p2 p3 j
  else if Nat.beq j 5 && Nat.blt i 4 then patGet4 p0 p1 p2 p3 i
  else 0

def adjL1_5 (base : Nat → Nat → Nat) (p0 p1 p2 p3 p4 er ev : Nat) (i j : Nat) : Nat :=
  if Nat.blt i 5 && Nat.blt j 5 then base i j
  else if (Nat.beq i 0 && Nat.beq j 5) || (Nat.beq i 5 && Nat.beq j 0) then er
  else if (Nat.beq i 5 && Nat.beq j 6) || (Nat.beq i 6 && Nat.beq j 5) then ev
  else if Nat.beq i 6 && Nat.blt j 5 then patGet5 p0 p1 p2 p3 p4 j
  else if Nat.beq j 6 && Nat.blt i 5 then patGet5 p0 p1 p2 p3 p4 i
  else 0

def mL1_4 (deg : Nat → Nat) (p0 p1 p2 p3 : Nat) (i : Nat) : Nat :=
  if Nat.blt i 4 then 4 - (deg i + if Nat.beq i 0 then 1 else 0) - nz (patGet4 p0 p1 p2 p3 i)
  else 2

def mL1_5 (deg : Nat → Nat) (p0 p1 p2 p3 p4 : Nat) (i : Nat) : Nat :=
  if Nat.blt i 5 then 4 - (deg i + if Nat.beq i 0 then 1 else 0) - nz (patGet5 p0 p1 p2 p3 p4 i)
  else 2

def adjL2_4 (base : Nat → Nat → Nat) (p0 p1 p2 p3 wt wpl wvp : Nat) (i j : Nat) : Nat :=
  let wvl := (wvp + wpl) % 3
  if Nat.blt i 4 && Nat.blt j 4 then base i j
  else if (Nat.beq i 0 && Nat.beq j 4) || (Nat.beq i 4 && Nat.beq j 0) then wt + 1
  else if (Nat.beq i 4 && Nat.beq j 5) || (Nat.beq i 5 && Nat.beq j 4) then wpl + 1
  else if (Nat.beq i 6 && Nat.beq j 4) || (Nat.beq i 4 && Nat.beq j 6) then wvp + 1
  else if (Nat.beq i 6 && Nat.beq j 5) || (Nat.beq i 5 && Nat.beq j 6) then wvl + 1
  else if Nat.beq i 6 && Nat.blt j 4 then patGet4 p0 p1 p2 p3 j
  else if Nat.beq j 6 && Nat.blt i 4 then patGet4 p0 p1 p2 p3 i
  else 0

def adjL2_5 (base : Nat → Nat → Nat) (p0 p1 p2 p3 p4 wt wpl wvp : Nat) (i j : Nat) : Nat :=
  let wvl := (wvp + wpl) % 3
  if Nat.blt i 5 && Nat.blt j 5 then base i j
  else if (Nat.beq i 0 && Nat.beq j 5) || (Nat.beq i 5 && Nat.beq j 0) then wt + 1
  else if (Nat.beq i 5 && Nat.beq j 6) || (Nat.beq i 6 && Nat.beq j 5) then wpl + 1
  else if (Nat.beq i 7 && Nat.beq j 5) || (Nat.beq i 5 && Nat.beq j 7) then wvp + 1
  else if (Nat.beq i 7 && Nat.beq j 6) || (Nat.beq i 6 && Nat.beq j 7) then wvl + 1
  else if Nat.beq i 7 && Nat.blt j 5 then patGet5 p0 p1 p2 p3 p4 j
  else if Nat.beq j 7 && Nat.blt i 5 then patGet5 p0 p1 p2 p3 p4 i
  else 0

def mL2_4 (deg : Nat → Nat) (p0 p1 p2 p3 : Nat) (i : Nat) : Nat :=
  if Nat.blt i 4 then 4 - (deg i + if Nat.beq i 0 then 1 else 0) - nz (patGet4 p0 p1 p2 p3 i)
  else if Nat.beq i 4 then 1 else 2

def mL2_5 (deg : Nat → Nat) (p0 p1 p2 p3 p4 : Nat) (i : Nat) : Nat :=
  if Nat.blt i 5 then 4 - (deg i + if Nat.beq i 0 then 1 else 0) - nz (patGet5 p0 p1 p2 p3 p4 i)
  else if Nat.beq i 5 then 1 else 2

def adjStalled3 (xy xz yz vz : Nat) (i j : Nat) : Nat :=
  if (Nat.beq i 0 && Nat.beq j 1) || (Nat.beq i 1 && Nat.beq j 0) then xy + 1
  else if (Nat.beq i 0 && Nat.beq j 2) || (Nat.beq i 2 && Nat.beq j 0) then xz + 1
  else if (Nat.beq i 1 && Nat.beq j 2) || (Nat.beq i 2 && Nat.beq j 1) then yz + 1
  else if (Nat.beq i 3 && (Nat.beq j 0 || Nat.beq j 1)) ||
          (Nat.beq j 3 && (Nat.beq i 0 || Nat.beq i 1)) then 2
  else if (Nat.beq i 3 && Nat.beq j 2) || (Nat.beq i 2 && Nat.beq j 3) then vz
  else 0

def adjSubdiv (nc : Nat) (base : Nat → Nat → Nat) (u v w1 w2 : Nat) (i j : Nat) : Nat :=
  if Nat.blt i nc && Nat.blt j nc then
    if (Nat.beq i u && Nat.beq j v) || (Nat.beq i v && Nat.beq j u) then 0 else base i j
  else if (Nat.beq i nc && Nat.beq j u) || (Nat.beq i u && Nat.beq j nc) then w1 + 1
  else if (Nat.beq i nc && Nat.beq j v) || (Nat.beq i v && Nat.beq j nc) then w2 + 1
  else 0

def adjStep3bi (nc : Nat) (base : Nat → Nat → Nat) (y z x wy wz wx : Nat) (i j : Nat) : Nat :=
  if Nat.blt i nc && Nat.blt j nc then
    if (Nat.beq i y && Nat.beq j z) || (Nat.beq i z && Nat.beq j y) then 0 else base i j
  else if (Nat.beq i nc && Nat.beq j y) || (Nat.beq i y && Nat.beq j nc) then wy + 1
  else if (Nat.beq i nc && Nat.beq j z) || (Nat.beq i z && Nat.beq j nc) then wz + 1
  else if (Nat.beq i nc && Nat.beq j x) || (Nat.beq i x && Nat.beq j nc) then wx + 1
  else 0

def adj5vert (ez ex ey wx wy wz : Nat) (i j : Nat) : Nat :=
  if (Nat.beq i 0 && (Nat.beq j 1 || Nat.beq j 2)) ||
     (Nat.beq j 0 && (Nat.beq i 1 || Nat.beq i 2)) then 2
  else if (Nat.beq i 0 && Nat.beq j 3) || (Nat.beq i 3 && Nat.beq j 0) then ez + 1
  else if (Nat.beq i 1 && Nat.beq j 3) || (Nat.beq i 3 && Nat.beq j 1) then ex + 1
  else if (Nat.beq i 2 && Nat.beq j 3) || (Nat.beq i 3 && Nat.beq j 2) then ey + 1
  else if (Nat.beq i 1 && Nat.beq j 4) || (Nat.beq i 4 && Nat.beq j 1) then wx + 1
  else if (Nat.beq i 2 && Nat.beq j 4) || (Nat.beq i 4 && Nat.beq j 2) then wy + 1
  else if (Nat.beq i 3 && Nat.beq j 4) || (Nat.beq i 4 && Nat.beq j 3) then wz + 1
  else 0

def adjDeg2TriD (cc wpp wqq : Nat) (i j : Nat) : Nat :=
  if Nat.blt i 4 && Nat.blt j 4 then adjDiamond cc i j
  else if (Nat.beq i 0 && Nat.beq j 4) || (Nat.beq i 4 && Nat.beq j 0) then wpp + 1
  else if (Nat.beq i 1 && Nat.beq j 5) || (Nat.beq i 5 && Nat.beq j 1) then wqq + 1
  else if (Nat.beq i 4 && Nat.beq j 5) || (Nat.beq i 5 && Nat.beq j 4) then 1
  else if (Nat.beq i 6 && (Nat.beq j 4 || Nat.beq j 5)) ||
          (Nat.beq j 6 && (Nat.beq i 4 || Nat.beq i 5)) then 2
  else 0

def any4nz (p0 p1 p2 p3 : Nat) : Bool :=
  !Nat.beq p0 0 || !Nat.beq p1 0 || !Nat.beq p2 0 || !Nat.beq p3 0

def any5nz (p0 p1 p2 p3 p4 : Nat) : Bool :=
  !Nat.beq p0 0 || !Nat.beq p1 0 || !Nat.beq p2 0 || !Nat.beq p3 0 || !Nat.beq p4 0

private def pt_L0_cut_diamond : T4 Wit := .N (.N (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 3, 0] [4, 3, 1, 2, 0])) (.L (.P2 2 [4, 0, 2] [4, 0, 3, 1, 2])) (.L (.P2 2 [4, 1, 2] [4, 1, 3, 0, 2]))) (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0]))) (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0]))) (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])))) (.N (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0]))) (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0]))) (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0]))) (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])))) (.N (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0]))) (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0]))) (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0]))) (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])))) (.N (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0]))) (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0]))) (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0]))) (.N (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0])) (.L (.P2 0 [4, 2, 0] [4, 2, 1, 3, 0]))))
private def pt_L0_sin_diamond : T4 Wit := .N (.N (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [1, 4, 2])) (.L (.Z [0, 4, 3])) (.L (.Z [0, 4, 3, 1, 2]))) (.N (.L (.C2 0 4 [0, 2, 1, 3, 4] [0, 3, 4])) (.L (.Z [0, 4, 1, 3])) (.L (.Z [0, 4, 2])) (.L (.Z [0, 4, 2, 1, 3]))) (.N (.L (.C2 0 4 [0, 2, 4] [0, 3, 1, 2, 4])) (.L (.C3 0 4 [0, 4] [0, 2, 1, 3, 4] [0, 3, 4])) (.L (.C3 1 4 [1, 3, 4] [1, 3, 0, 4] [1, 2, 0, 3, 4])) (.L (.C3 2 3 [2, 3] [2, 1, 4, 0, 3] [2, 1, 3]))) (.N (.L (.C3 2 4 [2, 3, 4] [2, 1, 3, 0, 4] [2, 0, 4])) (.L (.Z [2, 4, 3])) (.L (.C3 0 4 [0, 4] [0, 3, 1, 2, 4] [0, 2, 4])) (.L (.C3 3 4 [3, 2, 4] [3, 1, 2, 0, 4] [3, 0, 4])))) (.N (.N (.L (.C3 1 4 [1, 2, 4] [1, 3, 0, 4] [1, 3, 0, 2, 4])) (.L (.C3 2 4 [2, 0, 4] [2, 0, 3, 1, 4] [2, 1, 4])) (.L (.C3 2 4 [2, 1, 4] [2, 1, 3, 0, 4] [2, 0, 4])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])))) (.N (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])))) (.N (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))))
private def pt_L0_d3_diamond : T4 Wit := .N (.N (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 4, 3])) (.L (.Z [0, 4, 3, 1, 2])) (.L (.Z [1, 4, 2]))) (.N (.L (.Z [0, 3, 4, 1, 2])) (.L (.Z [0, 4, 2])) (.L (.Z [0, 4, 2, 1, 3])) (.L (.Z [1, 4, 3]))) (.N (.L (.Z [0, 3, 4, 2])) (.L (.Z [0, 4, 1, 3])) (.L (.Z [2, 4, 3])) (.L (.C3 0 4 [0, 4] [0, 2, 1, 3, 4] [0, 3, 4]))) (.N (.L (.C3 0 4 [0, 4] [0, 3, 1, 2, 4] [0, 2, 4])) (.L (.C3 1 4 [1, 4] [1, 3, 0, 2, 4] [1, 3, 4])) (.L (.C3 2 4 [2, 3, 4] [2, 1, 3, 0, 4] [2, 1, 4])) (.L (.C3 3 4 [3, 2, 4] [3, 1, 2, 0, 4] [3, 1, 4])))) (.N (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])))) (.N (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])))) (.N (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))))
private def pt_L0_cut_k4 : T4 Wit := .N (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [1, 4, 2])) (.L (.P2 1 [4, 0, 1] [4, 0, 3, 2, 1])) (.L (.P2 0 [4, 3, 0] [4, 3, 2, 1, 0]))) (.N (.L (.Z [0, 4, 1])) (.L (.Z [0, 4, 1, 2, 3])) (.L (.P2 2 [4, 0, 2] [4, 1, 0, 3, 2])) (.L (.P2 0 [4, 1, 0] [4, 1, 2, 3, 0]))) (.N (.L (.Z [0, 3, 4, 1])) (.L (.Z [1, 4, 3])) (.L (.P2 0 [4, 2, 0] [4, 2, 3, 0])) (.L (.Z [0, 4, 2]))) (.N (.L (.Z [0, 4, 2, 3])) (.L (.P2 2 [4, 0, 3, 2] [4, 1, 2])) (.L (.Z [0, 3, 4, 2, 1])) (.L (.P2 3 [4, 1, 3] [4, 2, 1, 0, 3])))) (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])))) (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])))) (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))))
private def pt_L0_sin_k4 : T4 Wit := .N (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [1, 4, 2])) (.L (.Z [0, 4, 3])) (.L (.Z [0, 4, 3, 2, 1]))) (.N (.L (.Z [0, 3, 4, 1])) (.L (.Z [0, 4, 2])) (.L (.Z [1, 4, 3])) (.L (.Z [0, 4, 2, 3]))) (.N (.L (.Z [0, 3, 4, 2, 1])) (.L (.Z [0, 4, 1])) (.L (.Z [0, 4, 1, 2, 3])) (.L (.Z [2, 4, 3]))) (.N (.L (.C3 0 2 [0, 2] [0, 3, 4, 1, 2] [0, 3, 2])) (.L (.C3 1 3 [1, 3] [1, 2, 4, 0, 3] [1, 2, 3])) (.L (.C3 0 4 [0, 2, 4] [0, 1, 2, 3, 4] [0, 3, 4])) (.L (.C3 1 4 [1, 3, 4] [1, 0, 3, 2, 4] [1, 2, 4])))) (.N (.N (.L (.C3 2 4 [2, 0, 4] [2, 1, 0, 3, 4] [2, 3, 4])) (.L (.C3 3 4 [3, 1, 4] [3, 0, 1, 2, 4] [3, 2, 4])) (.L (.C3 0 4 [0, 1, 4] [0, 3, 2, 4] [0, 2, 4])) (.L (.C3 0 4 [0, 2, 4] [0, 3, 2, 1, 4] [0, 1, 4]))) (.N (.L (.C3 0 4 [0, 3, 4] [0, 3, 2, 4] [0, 2, 4])) (.L (.C3 1 4 [1, 0, 4] [1, 2, 3, 4] [1, 3, 4])) (.L (.C3 1 4 [1, 3, 4] [1, 2, 3, 0, 4] [1, 0, 4])) (.L (.C3 2 4 [2, 0, 4] [2, 3, 0, 1, 4] [2, 1, 4]))) (.N (.L (.C3 2 4 [2, 1, 4] [2, 3, 0, 4] [2, 0, 4])) (.L (.C3 3 4 [3, 1, 4] [3, 2, 1, 0, 4] [3, 0, 4])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])))) (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])))) (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))))
private def pt_L0_d3_k4 : T4 Wit := .N (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 4, 3])) (.L (.Z [0, 4, 3, 2, 1])) (.L (.Z [1, 4, 2]))) (.N (.L (.Z [0, 3, 4, 1])) (.L (.Z [0, 4, 2])) (.L (.Z [0, 4, 2, 3])) (.L (.Z [1, 4, 3]))) (.N (.L (.Z [0, 3, 4, 2, 1])) (.L (.Z [0, 4, 1])) (.L (.Z [0, 4, 1, 2, 3])) (.L (.Z [2, 4, 3]))) (.N (.L (.C3 0 4 [0, 2, 4] [0, 3, 2, 1, 4] [0, 3, 4])) (.L (.C3 1 4 [1, 3, 4] [1, 2, 3, 0, 4] [1, 2, 4])) (.L (.C3 2 4 [2, 0, 4] [2, 3, 0, 1, 4] [2, 3, 4])) (.L (.C3 3 4 [3, 1, 4] [3, 2, 1, 0, 4] [3, 2, 4])))) (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])))) (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])))) (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))))
private def pt_L0_cut_k23p : T4 Wit := .N (.N (.N (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 2, 0] [5, 2, 4, 1, 0])) (.L (.P2 0 [5, 3, 2, 0] [5, 3, 2, 4, 1, 0])) (.L (.P2 0 [5, 4, 2, 0] [5, 4, 2, 3, 1, 0]))) (.N (.L (.P2 1 [5, 0, 1] [5, 0, 2, 4, 1])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0]))) (.N (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0]))) (.N (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])))) (.N (.N (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0]))) (.N (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0]))) (.N (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0]))) (.N (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])))) (.N (.N (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0]))) (.N (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0]))) (.N (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0]))) (.N (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])))) (.N (.N (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0]))) (.N (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0]))) (.N (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0]))) (.N (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0]))))
private def pt_L0_sin_k23p : T4 Wit := .N (.N (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [1, 5, 2, 4])) (.L (.Z [0, 5, 3, 2])) (.L (.Z [0, 5, 3, 2, 4, 1]))) (.N (.L (.C2 0 5 [0, 2, 3, 1, 4, 5] [0, 2, 4, 5])) (.L (.Z [0, 5, 4, 2])) (.L (.Z [0, 5, 4, 2, 3, 1])) (.L (.C2 0 5 [0, 2, 3, 5] [0, 2, 4, 1, 3, 5]))) (.N (.L (.Z [0, 5, 1])) (.L (.Z [0, 5, 1, 4, 2])) (.L (.C3 0 1 [0, 1] [0, 5, 3, 2, 4, 1] [0, 5, 3, 1])) (.L (.C3 0 1 [0, 1] [0, 5, 4, 2, 3, 1] [0, 5, 4, 1]))) (.N (.L (.C3 0 2 [0, 2] [0, 5, 1, 4, 2] [0, 1, 4, 2])) (.L (.Z [0, 5, 2])) (.L (.Z [0, 5, 2, 4, 1])) (.L (.C2 0 5 [0, 1, 4, 2, 5] [0, 2, 5])))) (.N (.N (.L (.C3 0 3 [0, 5, 2, 3] [0, 2, 3] [0, 5, 2, 4, 1, 3])) (.L (.C2 0 5 [0, 1, 5] [0, 2, 4, 1, 5])) (.L (.Z [3, 5, 4])) (.L (.C3 0 4 [0, 5, 2, 4] [0, 2, 4] [0, 5, 2, 3, 1, 4]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])))) (.N (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])))) (.N (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))))
private def pt_L0_d3_k23p : T4 Wit := .N (.N (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 5, 3, 2])) (.L (.Z [0, 5, 3, 2, 4, 1])) (.L (.Z [1, 5, 2, 4]))) (.N (.L (.Z [0, 5, 4, 2])) (.L (.Z [0, 5, 4, 2, 3, 1])) (.L (.Z [1, 4, 5, 3])) (.L (.Z [3, 5, 4]))) (.N (.L (.C3 0 1 [0, 1] [0, 2, 4, 5, 3, 1] [0, 2, 4, 1])) (.L (.Z [0, 5, 1])) (.L (.Z [0, 5, 1, 4, 2])) (.L (.C3 0 1 [0, 1] [0, 5, 4, 2, 3, 1] [0, 5, 4, 1]))) (.N (.L (.C3 0 2 [0, 2] [0, 1, 4, 5, 3, 2] [0, 1, 4, 2])) (.L (.Z [1, 4, 2, 5, 3])) (.L (.Z [2, 5, 3])) (.L (.Z [1, 5, 4])))) (.N (.N (.L (.Z [1, 5, 4, 2, 3])) (.L (.C3 0 2 [0, 2] [0, 5, 1, 4, 2] [0, 5, 3, 2])) (.L (.Z [0, 5, 2])) (.L (.Z [0, 5, 2, 4, 1]))) (.N (.L (.Z [1, 4, 5, 2, 3])) (.L (.Z [1, 5, 3])) (.L (.Z [1, 5, 3, 2, 4])) (.L (.Z [2, 5, 4]))) (.N (.L (.C3 0 1 [0, 1] [0, 5, 2, 4, 1] [0, 5, 3, 1])) (.L (.C3 0 2 [0, 2] [0, 5, 1, 4, 2] [0, 5, 4, 2])) (.L (.C3 0 3 [0, 5, 2, 3] [0, 2, 3] [0, 5, 2, 4, 1, 3])) (.L (.C3 3 5 [3, 4, 5] [3, 2, 4, 1, 5] [3, 2, 5]))) (.N (.L (.C3 4 5 [4, 3, 5] [4, 2, 3, 1, 5] [4, 2, 5])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])))) (.N (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])))) (.N (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))))
private def pt_pendBase_sin_diamond : T4 Wit := .N (.N (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [1, 4, 2])) (.L (.C2 1 4 [1, 2, 0, 3, 4] [1, 3, 4])) (.L (.Z [0, 3, 4, 1, 2]))) (.N (.L (.Z [1, 4, 3])) (.L (.Z [0, 4, 1, 3])) (.L (.C2 1 4 [1, 2, 4] [1, 3, 0, 2, 4])) (.L (.C3 1 4 [1, 4] [1, 2, 0, 3, 4] [1, 3, 4]))) (.N (.L (.Z [0, 4, 2])) (.L (.Z [0, 4, 2, 1, 3])) (.L (.C3 2 3 [2, 3] [2, 1, 4, 0, 3] [2, 1, 3])) (.L (.C3 2 4 [2, 3, 4] [2, 0, 3, 1, 4] [2, 1, 4]))) (.N (.L (.Z [2, 4, 3])) (.L (.C3 0 4 [0, 2, 4] [0, 3, 1, 4] [0, 3, 1, 2, 4])) (.L (.C3 1 4 [1, 4] [1, 3, 0, 2, 4] [1, 2, 4])) (.L (.C3 2 4 [2, 1, 4] [2, 1, 3, 0, 4] [2, 0, 4])))) (.N (.N (.L (.C3 3 4 [3, 2, 4] [3, 0, 2, 1, 4] [3, 1, 4])) (.L (.Z [0, 4, 3])) (.L (.C3 0 4 [0, 3, 4] [0, 3, 1, 4] [0, 2, 1, 3, 4])) (.L (.C3 2 4 [2, 0, 4] [2, 0, 3, 1, 4] [2, 1, 4]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])))) (.N (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])))) (.N (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))) (.N (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2])) (.L (.Z [0, 3, 1, 4, 2]))))
private def pt_pendBase_cut_diamond : T4 Wit := .N (.N (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 3, 0, 2, 1] [4, 3, 1])) (.L (.P2 2 [4, 0, 2] [4, 0, 3, 1, 2])) (.L (.P2 2 [4, 1, 2] [4, 1, 3, 0, 2]))) (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1]))) (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1]))) (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])))) (.N (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1]))) (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1]))) (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1]))) (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])))) (.N (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1]))) (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1]))) (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1]))) (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])))) (.N (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1]))) (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1]))) (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1]))) (.N (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1])) (.L (.P2 1 [4, 2, 0, 3, 1] [4, 2, 1]))))
private def pt_pendBase_sin_k4 : T4 Wit := .N (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [1, 4, 2])) (.L (.Z [0, 4, 3])) (.L (.Z [0, 4, 3, 2, 1]))) (.N (.L (.Z [0, 3, 4, 1])) (.L (.Z [0, 4, 2])) (.L (.Z [1, 4, 3])) (.L (.Z [0, 4, 2, 3]))) (.N (.L (.Z [0, 3, 4, 2, 1])) (.L (.Z [0, 4, 1])) (.L (.Z [0, 4, 1, 2, 3])) (.L (.Z [2, 4, 3]))) (.N (.L (.C3 1 3 [1, 3] [1, 2, 4, 0, 3] [1, 2, 3])) (.L (.C3 1 4 [1, 3, 4] [1, 0, 3, 2, 4] [1, 2, 4])) (.L (.C3 2 4 [2, 0, 4] [2, 1, 0, 3, 4] [2, 3, 4])) (.L (.C3 3 4 [3, 1, 4] [3, 0, 1, 2, 4] [3, 2, 4])))) (.N (.N (.L (.C3 1 4 [1, 0, 4] [1, 2, 3, 4] [1, 3, 4])) (.L (.C3 1 4 [1, 2, 4] [1, 2, 3, 4] [1, 3, 4])) (.L (.C3 1 4 [1, 3, 4] [1, 2, 3, 0, 4] [1, 0, 4])) (.L (.C3 2 4 [2, 0, 4] [2, 3, 0, 1, 4] [2, 1, 4]))) (.N (.L (.C3 2 4 [2, 1, 4] [2, 3, 0, 4] [2, 0, 4])) (.L (.C3 2 4 [2, 1, 4] [2, 3, 4] [2, 3, 0, 1, 4])) (.L (.C3 2 4 [2, 3, 4] [2, 1, 4] [2, 1, 0, 3, 4])) (.L (.C3 3 4 [3, 1, 4] [3, 2, 1, 0, 4] [3, 0, 4]))) (.N (.L (.C3 3 4 [3, 2, 4] [3, 2, 1, 4] [3, 1, 4])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])))) (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])))) (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))))
private def pt_pendBase_cut_k4 : T4 Wit := .N (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [1, 4, 2])) (.L (.P2 1 [4, 0, 1] [4, 0, 3, 2, 1])) (.L (.P2 2 [4, 1, 0, 3, 2] [4, 1, 2]))) (.N (.L (.Z [0, 3, 4, 2, 1])) (.L (.Z [2, 4, 3])) (.L (.P2 3 [4, 1, 2, 3] [4, 2, 3])) (.L (.P2 1 [4, 2, 1] [4, 2, 3, 0, 1]))) (.N (.L (.Z [0, 3, 4, 1])) (.L (.Z [1, 4, 3])) (.L (.P2 3 [4, 1, 3] [4, 2, 1, 0, 3])) (.L (.P2 1 [4, 3, 1] [4, 3, 2, 1]))) (.N (.L (.Z [0, 4, 1])) (.L (.Z [0, 4, 1, 2, 3])) (.L (.Z [0, 4, 2])) (.L (.Z [0, 3, 2, 4, 1])))) (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])))) (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])))) (.N (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))) (.N (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1])) (.L (.Z [0, 3, 2, 4, 1]))))
private def pt_pendBase_sin_k23p : T4 Wit := .N (.N (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [1, 5, 2, 4])) (.L (.Z [0, 5, 3, 2])) (.L (.Z [0, 5, 3, 2, 4, 1]))) (.N (.L (.Z [0, 5, 4, 2])) (.L (.Z [0, 5, 4, 2, 3, 1])) (.L (.Z [1, 4, 5, 3])) (.L (.Z [3, 5, 4]))) (.N (.L (.Z [0, 5, 1])) (.L (.Z [0, 5, 1, 4, 2])) (.L (.Z [1, 4, 2, 5, 3])) (.L (.Z [1, 5, 4, 2, 3]))) (.N (.L (.Z [2, 5, 3])) (.L (.Z [1, 5, 4])) (.L (.Z [0, 5, 2])) (.L (.Z [0, 5, 2, 4, 1])))) (.N (.N (.L (.Z [1, 4, 5, 2, 3])) (.L (.Z [1, 5, 3])) (.L (.Z [1, 5, 3, 2, 4])) (.L (.Z [2, 5, 4]))) (.N (.L (.C3 0 1 [0, 1] [0, 2, 4, 5, 3, 1] [0, 2, 4, 1])) (.L (.C3 3 4 [3, 4] [3, 2, 0, 5, 1, 4] [3, 2, 4])) (.L (.C3 3 5 [3, 4, 5] [3, 1, 4, 2, 5] [3, 2, 5])) (.L (.C3 4 5 [4, 3, 5] [4, 1, 3, 2, 5] [4, 2, 5]))) (.N (.L (.C3 3 4 [3, 4] [3, 2, 5, 0, 1, 4] [3, 2, 4])) (.L (.C3 3 4 [3, 4] [3, 2, 5, 1, 4] [3, 2, 4])) (.L (.C3 0 5 [0, 1, 5] [0, 2, 3, 1, 4, 5] [0, 2, 4, 5])) (.L (.C3 1 5 [1, 0, 5] [1, 3, 2, 4, 5] [1, 4, 5]))) (.N (.L (.C3 3 5 [3, 4, 5] [3, 2, 4, 1, 0, 5] [3, 2, 4, 5])) (.L (.C3 4 5 [4, 3, 5] [4, 2, 3, 1, 0, 5] [4, 2, 3, 5])) (.L (.C3 0 5 [0, 1, 5] [0, 2, 4, 1, 3, 5] [0, 2, 3, 5])) (.L (.C3 0 5 [0, 2, 3, 5] [0, 1, 4, 2, 5] [0, 2, 5])))) (.N (.N (.L (.C3 0 5 [0, 2, 3, 5] [0, 2, 4, 1, 5] [0, 1, 5])) (.L (.C3 0 5 [0, 2, 4, 5] [0, 1, 4, 2, 5] [0, 2, 5])) (.L (.C3 0 5 [0, 2, 4, 5] [0, 2, 4, 1, 5] [0, 1, 5])) (.L (.C3 0 5 [0, 2, 5] [0, 2, 3, 1, 4, 5] [0, 2, 4, 5]))) (.N (.L (.C3 0 5 [0, 2, 5] [0, 2, 4, 1, 3, 5] [0, 2, 3, 5])) (.L (.C3 1 5 [1, 0, 5] [1, 4, 2, 3, 5] [1, 3, 5])) (.L (.C3 1 5 [1, 3, 5] [1, 4, 2, 0, 5] [1, 0, 5])) (.L (.C3 1 5 [1, 4, 5] [1, 4, 2, 0, 5] [1, 0, 5]))) (.N (.L (.C3 3 5 [3, 4, 5] [3, 2, 4, 1, 5] [3, 1, 5])) (.L (.C3 4 5 [4, 3, 5] [4, 2, 3, 1, 5] [4, 1, 5])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])))) (.N (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))))
private def pt_pendBase_cut_k23p : T4 Wit := .N (.N (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [1, 5, 2, 4])) (.L (.P2 1 [5, 0, 1] [5, 0, 2, 4, 1])) (.L (.P2 0 [5, 3, 2, 0] [5, 3, 2, 4, 1, 0]))) (.N (.L (.Z [0, 5, 1])) (.L (.Z [0, 5, 1, 4, 2])) (.L (.Z [1, 5, 4])) (.L (.Z [1, 5, 4, 2, 3]))) (.N (.L (.P2 0 [5, 2, 0] [5, 2, 4, 1, 0])) (.L (.Z [0, 5, 3, 2])) (.L (.Z [0, 5, 3, 2, 4, 1])) (.L (.Z [3, 5, 4]))) (.N (.L (.C3 3 4 [3, 4] [3, 2, 0, 5, 1, 4] [3, 2, 4])) (.L (.P2 0 [5, 1, 0] [5, 1, 4, 2, 0])) (.L (.P2 0 [5, 4, 2, 0] [5, 4, 2, 3, 1, 0])) (.L (.P2 2 [5, 1, 4, 2] [5, 3, 2])))) (.N (.N (.L (.P2 3 [5, 4, 3] [5, 2, 4, 1, 3])) (.L (.P2 2 [5, 1, 4, 2] [5, 4, 2])) (.L (.P2 4 [5, 3, 4] [5, 2, 3, 1, 4])) (.L (.Z [0, 5, 2, 4, 1]))) (.N (.L (.Z [0, 5, 4, 2, 3, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])))) (.N (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])))) (.N (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))) (.N (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1])) (.L (.Z [0, 2, 5, 1]))))
private def it_L0_cut_diamond : T4 Nat := .N (.N (.N (.N (.L 0) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))))
private def it_L0_sin_diamond : T4 Nat := .N (.N (.N (.N (.L 0) (.L 4) (.L 4) (.L 4)) (.N (.L 8) (.L 4) (.L 4) (.L 4)) (.N (.L 8) (.L 4) (.L 4) (.L 4)) (.N (.L 8) (.L 4) (.L 4) (.L 4))) (.N (.N (.L 0) (.L 4) (.L 4) (.L 4)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 8) (.L 4) (.L 4) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 0) (.L 4) (.L 4) (.L 4)) (.N (.L 8) (.L 4) (.L 4) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 4) (.L 4) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 8) (.L 4) (.L 4) (.L 4)))) (.N (.N (.N (.L 0) (.L 3) (.L 9) (.L 2)) (.N (.L 7) (.L 3) (.L 7) (.L 2)) (.N (.L 14) (.L 3) (.L 9) (.L 2)) (.N (.L 6) (.L 3) (.L 6) (.L 2))) (.N (.N (.L 0) (.L 3) (.L 9) (.L 2)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 14) (.L 3) (.L 9) (.L 2)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 5) (.L 3) (.L 5) (.L 2)) (.N (.L 5) (.L 3) (.L 5) (.L 2)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 11) (.L 3) (.L 9) (.L 2)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 6) (.L 3) (.L 6) (.L 2)))) (.N (.N (.N (.L 0) (.L 12) (.L 2) (.L 3)) (.N (.L 15) (.L 13) (.L 2) (.L 3)) (.N (.L 6) (.L 6) (.L 2) (.L 3)) (.N (.L 7) (.L 7) (.L 2) (.L 3))) (.N (.N (.L 5) (.L 5) (.L 2) (.L 3)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 5) (.L 5) (.L 2) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 11) (.L 12) (.L 2) (.L 3)) (.N (.L 15) (.L 13) (.L 2) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 18) (.L 12) (.L 2) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 7) (.L 7) (.L 2) (.L 3)))) (.N (.N (.N (.L 0) (.L 2) (.L 3) (.L 10)) (.N (.L 6) (.L 2) (.L 3) (.L 6)) (.N (.L 7) (.L 2) (.L 3) (.L 7)) (.N (.L 16) (.L 2) (.L 3) (.L 10))) (.N (.N (.L 11) (.L 2) (.L 3) (.L 10)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 7) (.L 2) (.L 3) (.L 7)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 17) (.L 2) (.L 3) (.L 10)) (.N (.L 6) (.L 2) (.L 3) (.L 6)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 5) (.L 2) (.L 3) (.L 5)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 5) (.L 2) (.L 3) (.L 5))))
private def it_L0_d3_diamond : T4 Nat := .N (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 4) (.L 13) (.L 7)) (.N (.L 0) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 10) (.L 7) (.L 4)) (.N (.L 0) (.L 3) (.L 3) (.L 3)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 3) (.L 3) (.L 3)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 7) (.L 4) (.L 8)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 2) (.L 6) (.L 1)) (.N (.L 0) (.L 2) (.L 11) (.L 1)) (.N (.L 0) (.L 2) (.L 5) (.L 1))) (.N (.N (.L 0) (.L 2) (.L 11) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 12) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 2) (.L 7) (.L 1)) (.N (.L 6) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 2) (.L 4) (.L 1)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 5) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 10) (.L 1) (.L 2)) (.N (.L 0) (.L 5) (.L 1) (.L 2)) (.N (.L 0) (.L 6) (.L 1) (.L 2))) (.N (.N (.L 0) (.L 4) (.L 1) (.L 2)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 5) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 14) (.L 1) (.L 2)) (.N (.L 15) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 7) (.L 1) (.L 2)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 6) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 1) (.L 2) (.L 5)) (.N (.L 0) (.L 1) (.L 2) (.L 6)) (.N (.L 0) (.L 1) (.L 2) (.L 8))) (.N (.N (.L 0) (.L 1) (.L 2) (.L 7)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 6) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 1) (.L 2) (.L 4)) (.N (.L 5) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 1) (.L 2) (.L 9)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 9) (.L 0) (.L 0) (.L 0))))
private def it_pendBase_sin_diamond : T4 Nat := .N (.N (.N (.N (.L 0) (.L 2) (.L 2) (.L 2)) (.N (.L 6) (.L 2) (.L 2) (.L 2)) (.N (.L 6) (.L 2) (.L 2) (.L 2)) (.N (.L 6) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 0) (.L 3) (.L 7) (.L 4)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 14) (.L 3) (.L 7) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 0) (.L 11) (.L 4) (.L 3)) (.N (.L 16) (.L 12) (.L 4) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 4) (.L 3) (.L 18)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 13) (.L 4) (.L 3) (.L 13)))) (.N (.N (.N (.L 0) (.L 2) (.L 2) (.L 2)) (.N (.L 6) (.L 2) (.L 2) (.L 2)) (.N (.L 6) (.L 2) (.L 2) (.L 2)) (.N (.L 6) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 0) (.L 3) (.L 7) (.L 4)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 14) (.L 3) (.L 7) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 5) (.L 5) (.L 4) (.L 3)) (.N (.L 5) (.L 5) (.L 4) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 10) (.L 4) (.L 3) (.L 17)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 8) (.L 4) (.L 3) (.L 8)))) (.N (.N (.N (.L 0) (.L 2) (.L 2) (.L 2)) (.N (.L 6) (.L 2) (.L 2) (.L 2)) (.N (.L 6) (.L 2) (.L 2) (.L 2)) (.N (.L 6) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 5) (.L 3) (.L 5) (.L 4)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 5) (.L 3) (.L 5) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 10) (.L 11) (.L 4) (.L 3)) (.N (.L 16) (.L 12) (.L 4) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 15) (.L 4) (.L 3) (.L 15)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 9) (.L 4) (.L 3) (.L 9)))) (.N (.N (.N (.L 0) (.L 2) (.L 2) (.L 2)) (.N (.L 6) (.L 2) (.L 2) (.L 2)) (.N (.L 6) (.L 2) (.L 2) (.L 2)) (.N (.L 6) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 10) (.L 3) (.L 7) (.L 4)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 9) (.L 3) (.L 7) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 19) (.L 11) (.L 4) (.L 3)) (.N (.L 8) (.L 8) (.L 4) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 5) (.L 4) (.L 3) (.L 5)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 5) (.L 4) (.L 3) (.L 5))))
private def it_pendBase_cut_diamond : T4 Nat := .N (.N (.N (.N (.L 0) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 2) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))))
private def it_L0_cut_k4 : T4 Nat := .N (.N (.N (.N (.L 0) (.L 3) (.L 3) (.L 3)) (.N (.L 10) (.L 3) (.L 3) (.L 3)) (.N (.L 10) (.L 3) (.L 3) (.L 3)) (.N (.L 10) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 7) (.L 3) (.L 3) (.L 3)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 7) (.L 3) (.L 3) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 7) (.L 3) (.L 3) (.L 3)) (.N (.L 7) (.L 3) (.L 3) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 7) (.L 3) (.L 3) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 7) (.L 3) (.L 3) (.L 3)))) (.N (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 6) (.L 6) (.L 6) (.L 6)) (.N (.L 11) (.L 8) (.L 11) (.L 9)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 4) (.L 4) (.L 4) (.L 4)))) (.N (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 6) (.L 6) (.L 6) (.L 6)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 15) (.L 9) (.L 8) (.L 14)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 5) (.L 5) (.L 5) (.L 5)))) (.N (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 13) (.L 13) (.L 9) (.L 8)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 12) (.L 12) (.L 9) (.L 8))))
private def it_L0_sin_k4 : T4 Nat := .N (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 8) (.L 14) (.L 11)) (.N (.L 0) (.L 15) (.L 11) (.L 8)) (.N (.L 0) (.L 11) (.L 8) (.L 20))) (.N (.N (.L 0) (.L 6) (.L 4) (.L 12)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 17) (.L 6) (.L 4) (.L 8)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 0) (.L 4) (.L 12) (.L 6)) (.N (.L 19) (.L 4) (.L 14) (.L 6)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 12) (.L 6) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 18) (.L 11) (.L 6) (.L 4)))) (.N (.N (.N (.L 0) (.L 3) (.L 16) (.L 2)) (.N (.L 5) (.L 3) (.L 5) (.L 2)) (.N (.L 7) (.L 3) (.L 7) (.L 2)) (.N (.L 13) (.L 3) (.L 8) (.L 2))) (.N (.N (.L 10) (.L 3) (.L 4) (.L 2)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 7) (.L 3) (.L 4) (.L 2)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 23) (.L 3) (.L 16) (.L 2)) (.N (.L 5) (.L 3) (.L 5) (.L 2)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 9) (.L 3) (.L 6) (.L 2)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 9) (.L 3) (.L 6) (.L 2)))) (.N (.N (.N (.L 0) (.L 22) (.L 2) (.L 3)) (.N (.L 7) (.L 7) (.L 2) (.L 3)) (.N (.L 13) (.L 15) (.L 2) (.L 3)) (.N (.L 5) (.L 5) (.L 2) (.L 3))) (.N (.N (.L 25) (.L 6) (.L 2) (.L 3)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 17) (.L 6) (.L 2) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 9) (.L 4) (.L 2) (.L 3)) (.N (.L 7) (.L 4) (.L 2) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 10) (.L 10) (.L 2) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 5) (.L 5) (.L 2) (.L 3)))) (.N (.N (.N (.L 0) (.L 2) (.L 3) (.L 21)) (.N (.L 13) (.L 2) (.L 3) (.L 11)) (.N (.L 5) (.L 2) (.L 3) (.L 5)) (.N (.L 7) (.L 2) (.L 3) (.L 7))) (.N (.N (.L 9) (.L 2) (.L 3) (.L 9)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 5) (.L 2) (.L 3) (.L 5)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 10) (.L 2) (.L 3) (.L 6)) (.N (.L 10) (.L 2) (.L 3) (.L 6)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 24) (.L 2) (.L 3) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 7) (.L 2) (.L 3) (.L 4))))
private def it_L0_d3_k4 : T4 Nat := .N (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 7) (.L 4) (.L 8)) (.N (.L 0) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 4) (.L 12) (.L 7)) (.N (.L 0) (.L 3) (.L 3) (.L 3)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 3) (.L 3) (.L 3)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 11) (.L 7) (.L 4)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 2) (.L 5) (.L 1)) (.N (.L 0) (.L 2) (.L 6) (.L 1)) (.N (.L 0) (.L 2) (.L 8) (.L 1))) (.N (.N (.L 0) (.L 2) (.L 4) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 6) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 2) (.L 14) (.L 1)) (.N (.L 5) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 2) (.L 7) (.L 1)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 9) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 6) (.L 1) (.L 2)) (.N (.L 0) (.L 13) (.L 1) (.L 2)) (.N (.L 0) (.L 5) (.L 1) (.L 2))) (.N (.N (.L 0) (.L 7) (.L 1) (.L 2)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 15) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 4) (.L 1) (.L 2)) (.N (.L 6) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 10) (.L 1) (.L 2)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 5) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 1) (.L 2) (.L 11)) (.N (.L 0) (.L 1) (.L 2) (.L 5)) (.N (.L 0) (.L 1) (.L 2) (.L 6))) (.N (.N (.L 0) (.L 1) (.L 2) (.L 9)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 5) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 1) (.L 2) (.L 7)) (.N (.L 10) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 1) (.L 2) (.L 4)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 6) (.L 0) (.L 0) (.L 0))))
private def it_pendBase_sin_k4 : T4 Nat := .N (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 8) (.L 0) (.L 11)) (.N (.L 0) (.L 13) (.L 11) (.L 8)) (.N (.L 0) (.L 11) (.L 8) (.L 17))) (.N (.N (.L 0) (.L 6) (.L 4) (.L 22)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 15) (.L 6) (.L 4) (.L 8)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 0) (.L 4) (.L 0) (.L 6)) (.N (.L 0) (.L 4) (.L 0) (.L 6)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 21) (.L 6) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 24) (.L 11) (.L 6) (.L 4)))) (.N (.N (.N (.L 0) (.L 3) (.L 14) (.L 2)) (.N (.L 5) (.L 3) (.L 5) (.L 2)) (.N (.L 7) (.L 3) (.L 7) (.L 2)) (.N (.L 12) (.L 3) (.L 8) (.L 2))) (.N (.N (.L 10) (.L 3) (.L 4) (.L 2)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 7) (.L 3) (.L 4) (.L 2)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 19) (.L 3) (.L 14) (.L 2)) (.N (.L 5) (.L 3) (.L 5) (.L 2)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 9) (.L 3) (.L 6) (.L 2)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 9) (.L 3) (.L 6) (.L 2)))) (.N (.N (.N (.L 0) (.L 18) (.L 2) (.L 3)) (.N (.L 7) (.L 7) (.L 2) (.L 3)) (.N (.L 12) (.L 13) (.L 2) (.L 3)) (.N (.L 5) (.L 5) (.L 2) (.L 3))) (.N (.N (.L 23) (.L 6) (.L 2) (.L 3)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 15) (.L 6) (.L 2) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 9) (.L 4) (.L 2) (.L 3)) (.N (.L 7) (.L 4) (.L 2) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 10) (.L 10) (.L 2) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 5) (.L 5) (.L 2) (.L 3)))) (.N (.N (.N (.L 0) (.L 2) (.L 3) (.L 16)) (.N (.L 12) (.L 2) (.L 3) (.L 11)) (.N (.L 5) (.L 2) (.L 3) (.L 5)) (.N (.L 7) (.L 2) (.L 3) (.L 7))) (.N (.N (.L 9) (.L 2) (.L 3) (.L 9)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 5) (.L 2) (.L 3) (.L 5)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 10) (.L 2) (.L 3) (.L 6)) (.N (.L 10) (.L 2) (.L 3) (.L 6)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 20) (.L 2) (.L 3) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 7) (.L 2) (.L 3) (.L 4))))
private def it_pendBase_cut_k4 : T4 Nat := .N (.N (.N (.N (.L 0) (.L 11) (.L 11) (.L 11)) (.N (.L 7) (.L 4) (.L 7) (.L 5)) (.N (.L 7) (.L 7) (.L 5) (.L 4)) (.N (.L 7) (.L 5) (.L 4) (.L 7))) (.N (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 10) (.L 9) (.L 5) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 6) (.L 4) (.L 0) (.L 5)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 6) (.L 5) (.L 4) (.L 8)))) (.N (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 10) (.L 9) (.L 5) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 6) (.L 4) (.L 14) (.L 5)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 6) (.L 5) (.L 4) (.L 8)))) (.N (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 10) (.L 9) (.L 5) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 6) (.L 4) (.L 12) (.L 5)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 6) (.L 5) (.L 4) (.L 8)))) (.N (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 10) (.L 9) (.L 5) (.L 4)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 6) (.L 4) (.L 13) (.L 5)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 6) (.L 5) (.L 4) (.L 8))))
private def it_L0_cut_k23p : T4 Nat := .N (.N (.N (.N (.N (.L 0) (.L 3) (.L 3) (.L 3)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))))) (.N (.N (.N (.N (.L 4) (.L 3) (.L 3) (.L 3)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))))) (.N (.N (.N (.N (.L 4) (.L 3) (.L 3) (.L 3)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))))) (.N (.N (.N (.N (.L 4) (.L 3) (.L 3) (.L 3)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))))
private def it_L0_sin_k23p : T4 Nat := .N (.N (.N (.N (.N (.L 0) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4))) (.N (.N (.L 15) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4))) (.N (.N (.L 15) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4))) (.N (.N (.L 15) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)))) (.N (.N (.N (.L 17) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 15) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)))) (.N (.N (.N (.L 17) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 15) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 17) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4))) (.N (.N (.L 15) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4)) (.N (.L 7) (.L 4) (.L 4) (.L 4))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))))) (.N (.N (.N (.N (.L 0) (.L 6) (.L 11) (.L 5)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 10) (.L 6) (.L 10) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 13) (.L 6) (.L 11) (.L 5)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 10) (.L 6) (.L 10) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 14) (.L 6) (.L 11) (.L 5)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 10) (.L 6) (.L 10) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 16) (.L 6) (.L 11) (.L 5)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 10) (.L 6) (.L 10) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2)))) (.N (.N (.N (.L 8) (.L 6) (.L 8) (.L 5)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 8) (.L 6) (.L 8) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 8) (.L 6) (.L 8) (.L 5)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 8) (.L 6) (.L 8) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2)))) (.N (.N (.N (.L 9) (.L 6) (.L 9) (.L 5)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 9) (.L 6) (.L 9) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 9) (.L 6) (.L 9) (.L 5)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 9) (.L 6) (.L 9) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 12) (.L 6) (.L 12) (.L 5)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 12) (.L 6) (.L 12) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 13) (.L 6) (.L 13) (.L 5)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 13) (.L 6) (.L 13) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))))) (.N (.N (.N (.N (.L 0) (.L 11) (.L 5) (.L 6)) (.N (.L 10) (.L 10) (.L 5) (.L 6)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 14) (.L 11) (.L 5) (.L 6)) (.N (.L 10) (.L 10) (.L 5) (.L 6)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 16) (.L 11) (.L 5) (.L 6)) (.N (.L 10) (.L 10) (.L 5) (.L 6)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 13) (.L 11) (.L 5) (.L 6)) (.N (.L 10) (.L 10) (.L 5) (.L 6)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)))) (.N (.N (.N (.L 9) (.L 9) (.L 5) (.L 6)) (.N (.L 9) (.L 9) (.L 5) (.L 6)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 9) (.L 9) (.L 5) (.L 6)) (.N (.L 9) (.L 9) (.L 5) (.L 6)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)))) (.N (.N (.N (.L 12) (.L 12) (.L 5) (.L 6)) (.N (.L 12) (.L 12) (.L 5) (.L 6)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 16) (.L 16) (.L 5) (.L 6)) (.N (.L 19) (.L 18) (.L 5) (.L 6)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 8) (.L 8) (.L 5) (.L 6)) (.N (.L 8) (.L 8) (.L 5) (.L 6)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 8) (.L 8) (.L 5) (.L 6)) (.N (.L 8) (.L 8) (.L 5) (.L 6)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))))) (.N (.N (.N (.N (.L 0) (.L 5) (.L 6) (.L 11)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 10) (.L 5) (.L 6) (.L 10))) (.N (.N (.L 16) (.L 5) (.L 6) (.L 11)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 10) (.L 5) (.L 6) (.L 10))) (.N (.N (.L 13) (.L 5) (.L 6) (.L 11)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 10) (.L 5) (.L 6) (.L 10))) (.N (.N (.L 14) (.L 5) (.L 6) (.L 11)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 10) (.L 5) (.L 6) (.L 10)))) (.N (.N (.N (.L 12) (.L 5) (.L 6) (.L 12)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 12) (.L 5) (.L 6) (.L 12))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 14) (.L 5) (.L 6) (.L 14)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 14) (.L 5) (.L 6) (.L 14)))) (.N (.N (.N (.L 8) (.L 5) (.L 6) (.L 8)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 8) (.L 5) (.L 6) (.L 8))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 8) (.L 5) (.L 6) (.L 8)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 8) (.L 5) (.L 6) (.L 8))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 9) (.L 5) (.L 6) (.L 9)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 9) (.L 5) (.L 6) (.L 9))) (.N (.N (.L 9) (.L 5) (.L 6) (.L 9)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 9) (.L 5) (.L 6) (.L 9))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)))))
private def it_L0_d3_k23p : T4 Nat := .N (.N (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 7) (.L 6) (.L 8)) (.N (.L 0) (.L 6) (.L 8) (.L 7)) (.N (.L 0) (.L 8) (.L 7) (.L 6))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 7) (.L 6) (.L 8)) (.N (.L 0) (.L 6) (.L 8) (.L 7)) (.N (.L 0) (.L 8) (.L 7) (.L 6))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 7) (.L 6) (.L 8)) (.N (.L 0) (.L 6) (.L 8) (.L 7)) (.N (.L 0) (.L 8) (.L 7) (.L 6)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 7) (.L 6) (.L 12)) (.N (.L 0) (.L 6) (.L 12) (.L 7)) (.N (.L 0) (.L 12) (.L 7) (.L 6))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 16) (.L 20) (.L 15)) (.N (.L 14) (.L 0) (.L 0) (.L 0)) (.N (.L 13) (.L 0) (.L 0) (.L 0)) (.N (.L 21) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 7) (.L 6) (.L 12)) (.N (.L 0) (.L 6) (.L 12) (.L 7)) (.N (.L 0) (.L 12) (.L 7) (.L 6))) (.N (.N (.L 0) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 27) (.L 15) (.L 16)) (.N (.L 28) (.L 0) (.L 0) (.L 0)) (.N (.L 14) (.L 0) (.L 0) (.L 0)) (.N (.L 13) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 7) (.L 6) (.L 12)) (.N (.L 0) (.L 6) (.L 12) (.L 7)) (.N (.L 0) (.L 12) (.L 7) (.L 6))) (.N (.N (.L 0) (.L 15) (.L 16) (.L 23)) (.N (.L 13) (.L 0) (.L 0) (.L 0)) (.N (.L 22) (.L 0) (.L 0) (.L 0)) (.N (.L 14) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 3) (.L 0) (.L 0) (.L 0))))) (.N (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 2) (.L 2) (.L 2)) (.N (.L 0) (.L 5) (.L 8) (.L 4)) (.N (.L 0) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 0) (.L 5) (.L 11) (.L 4)) (.N (.L 2) (.L 0) (.L 0) (.L 0)) (.N (.L 18) (.L 0) (.L 0) (.L 0)) (.N (.L 1) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 5) (.L 11) (.L 4)) (.N (.L 2) (.L 0) (.L 0) (.L 0)) (.N (.L 14) (.L 0) (.L 0) (.L 0)) (.N (.L 1) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 5) (.L 11) (.L 4)) (.N (.L 2) (.L 0) (.L 0) (.L 0)) (.N (.L 13) (.L 0) (.L 0) (.L 0)) (.N (.L 1) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 5) (.L 9) (.L 4)) (.N (.L 2) (.L 0) (.L 0) (.L 0)) (.N (.L 9) (.L 0) (.L 0) (.L 0)) (.N (.L 1) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 9) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 5) (.L 10) (.L 4)) (.N (.L 2) (.L 0) (.L 0) (.L 0)) (.N (.L 10) (.L 0) (.L 0) (.L 0)) (.N (.L 1) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 10) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 5) (.L 16) (.L 4)) (.N (.L 2) (.L 0) (.L 0) (.L 0)) (.N (.L 17) (.L 0) (.L 0) (.L 0)) (.N (.L 1) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 18) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))))) (.N (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 7) (.L 4) (.L 5)) (.N (.L 0) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 0) (.L 11) (.L 4) (.L 5)) (.N (.L 13) (.L 0) (.L 0) (.L 0)) (.N (.L 1) (.L 0) (.L 0) (.L 0)) (.N (.L 2) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 11) (.L 4) (.L 5)) (.N (.L 24) (.L 0) (.L 0) (.L 0)) (.N (.L 1) (.L 0) (.L 0) (.L 0)) (.N (.L 2) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 11) (.L 4) (.L 5)) (.N (.L 14) (.L 0) (.L 0) (.L 0)) (.N (.L 1) (.L 0) (.L 0) (.L 0)) (.N (.L 2) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 10) (.L 4) (.L 5)) (.N (.L 10) (.L 0) (.L 0) (.L 0)) (.N (.L 1) (.L 0) (.L 0) (.L 0)) (.N (.L 2) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 10) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 25) (.L 4) (.L 5)) (.N (.L 17) (.L 0) (.L 0) (.L 0)) (.N (.L 1) (.L 0) (.L 0) (.L 0)) (.N (.L 2) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 26) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 9) (.L 4) (.L 5)) (.N (.L 9) (.L 0) (.L 0) (.L 0)) (.N (.L 1) (.L 0) (.L 0) (.L 0)) (.N (.L 2) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 9) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))))) (.N (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 1) (.L 1) (.L 1)) (.N (.L 0) (.L 2) (.L 2) (.L 2)) (.N (.L 0) (.L 4) (.L 5) (.L 6))) (.N (.N (.L 0) (.L 4) (.L 5) (.L 11)) (.N (.L 1) (.L 0) (.L 0) (.L 0)) (.N (.L 2) (.L 0) (.L 0) (.L 0)) (.N (.L 14) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 4) (.L 5) (.L 11)) (.N (.L 1) (.L 0) (.L 0) (.L 0)) (.N (.L 2) (.L 0) (.L 0) (.L 0)) (.N (.L 13) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 4) (.L 5) (.L 11)) (.N (.L 1) (.L 0) (.L 0) (.L 0)) (.N (.L 2) (.L 0) (.L 0) (.L 0)) (.N (.L 19) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 4) (.L 5) (.L 15)) (.N (.L 1) (.L 0) (.L 0) (.L 0)) (.N (.L 2) (.L 0) (.L 0) (.L 0)) (.N (.L 17) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 19) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 4) (.L 5) (.L 9)) (.N (.L 1) (.L 0) (.L 0) (.L 0)) (.N (.L 2) (.L 0) (.L 0) (.L 0)) (.N (.L 9) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 9) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 4) (.L 5) (.L 10)) (.N (.L 1) (.L 0) (.L 0) (.L 0)) (.N (.L 2) (.L 0) (.L 0) (.L 0)) (.N (.L 10) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 10) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 3) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))))
private def it_pendBase_sin_k23p : T4 Nat := .N (.N (.N (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 7) (.L 6) (.L 20)) (.N (.L 0) (.L 6) (.L 20) (.L 7)) (.N (.L 0) (.L 20) (.L 7) (.L 6))) (.N (.N (.L 0) (.L 16) (.L 35) (.L 19)) (.N (.L 10) (.L 7) (.L 6) (.L 10)) (.N (.L 36) (.L 6) (.L 20) (.L 7)) (.N (.L 12) (.L 12) (.L 7) (.L 6))) (.N (.N (.L 0) (.L 22) (.L 19) (.L 16)) (.N (.L 23) (.L 7) (.L 6) (.L 16)) (.N (.L 12) (.L 6) (.L 12) (.L 7)) (.N (.L 10) (.L 10) (.L 7) (.L 6))) (.N (.N (.L 0) (.L 19) (.L 16) (.L 33)) (.N (.L 12) (.L 7) (.L 6) (.L 12)) (.N (.L 10) (.L 6) (.L 10) (.L 7)) (.N (.L 31) (.L 19) (.L 7) (.L 6)))) (.N (.N (.N (.L 0) (.L 11) (.L 26) (.L 13)) (.N (.L 18) (.L 7) (.L 6) (.L 13)) (.N (.L 30) (.L 6) (.L 26) (.L 7)) (.N (.L 17) (.L 11) (.L 7) (.L 6))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 25) (.L 11) (.L 16) (.L 13)) (.N (.L 12) (.L 7) (.L 6) (.L 12)) (.N (.L 10) (.L 6) (.L 10) (.L 7)) (.N (.L 17) (.L 11) (.L 7) (.L 6)))) (.N (.N (.N (.L 0) (.L 40) (.L 13) (.L 11)) (.N (.L 41) (.L 7) (.L 6) (.L 11)) (.N (.L 17) (.L 6) (.L 13) (.L 7)) (.N (.L 18) (.L 18) (.L 7) (.L 6))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 25) (.L 22) (.L 13) (.L 11)) (.N (.L 23) (.L 7) (.L 6) (.L 11)) (.N (.L 12) (.L 6) (.L 12) (.L 7)) (.N (.L 10) (.L 10) (.L 7) (.L 6))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 0) (.L 13) (.L 11) (.L 34)) (.N (.L 17) (.L 7) (.L 6) (.L 17)) (.N (.L 18) (.L 6) (.L 11) (.L 7)) (.N (.L 32) (.L 13) (.L 7) (.L 6))) (.N (.N (.L 25) (.L 13) (.L 11) (.L 19)) (.N (.L 10) (.L 7) (.L 6) (.L 10)) (.N (.L 18) (.L 6) (.L 11) (.L 7)) (.N (.L 12) (.L 12) (.L 7) (.L 6))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))))) (.N (.N (.N (.N (.L 0) (.L 5) (.L 27) (.L 4)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 37) (.L 5) (.L 27) (.L 4)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 14) (.L 5) (.L 14) (.L 4)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 14) (.L 5) (.L 14) (.L 4)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 15) (.L 5) (.L 15) (.L 4)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 12) (.L 5) (.L 12) (.L 4)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 24) (.L 5) (.L 16) (.L 4)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 10) (.L 5) (.L 10) (.L 4)) (.N (.L 2) (.L 2) (.L 2) (.L 2)))) (.N (.N (.N (.L 8) (.L 5) (.L 8) (.L 4)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 8) (.L 5) (.L 8) (.L 4)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 8) (.L 5) (.L 8) (.L 4)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 8) (.L 5) (.L 8) (.L 4)) (.N (.L 2) (.L 2) (.L 2) (.L 2)))) (.N (.N (.N (.L 9) (.L 5) (.L 9) (.L 4)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 9) (.L 5) (.L 9) (.L 4)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 9) (.L 5) (.L 9) (.L 4)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 9) (.L 5) (.L 9) (.L 4)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 21) (.L 5) (.L 11) (.L 4)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 18) (.L 5) (.L 11) (.L 4)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 14) (.L 5) (.L 11) (.L 4)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 14) (.L 5) (.L 11) (.L 4)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))))) (.N (.N (.N (.N (.L 0) (.L 28) (.L 4) (.L 5)) (.N (.L 29) (.L 7) (.L 4) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 15) (.L 15) (.L 4) (.L 5)) (.N (.L 10) (.L 7) (.L 4) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 24) (.L 22) (.L 4) (.L 5)) (.N (.L 23) (.L 7) (.L 4) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 14) (.L 14) (.L 4) (.L 5)) (.N (.L 12) (.L 7) (.L 4) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)))) (.N (.N (.N (.L 9) (.L 9) (.L 4) (.L 5)) (.N (.L 9) (.L 7) (.L 4) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 9) (.L 9) (.L 4) (.L 5)) (.N (.L 9) (.L 7) (.L 4) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)))) (.N (.N (.N (.L 21) (.L 28) (.L 4) (.L 5)) (.N (.L 29) (.L 7) (.L 4) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 21) (.L 22) (.L 4) (.L 5)) (.N (.L 23) (.L 7) (.L 4) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 8) (.L 8) (.L 4) (.L 5)) (.N (.L 8) (.L 7) (.L 4) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 8) (.L 8) (.L 4) (.L 5)) (.N (.L 8) (.L 7) (.L 4) (.L 5)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))))) (.N (.N (.N (.N (.L 0) (.L 4) (.L 5) (.L 39)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 38) (.L 4) (.L 5) (.L 6))) (.N (.N (.L 24) (.L 4) (.L 5) (.L 19)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 12) (.L 4) (.L 5) (.L 6))) (.N (.N (.L 14) (.L 4) (.L 5) (.L 14)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 10) (.L 4) (.L 5) (.L 6))) (.N (.N (.L 15) (.L 4) (.L 5) (.L 15)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 15) (.L 4) (.L 5) (.L 6)))) (.N (.N (.N (.L 21) (.L 4) (.L 5) (.L 13)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 17) (.L 4) (.L 5) (.L 6))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 15) (.L 4) (.L 5) (.L 13)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 15) (.L 4) (.L 5) (.L 6)))) (.N (.N (.N (.L 8) (.L 4) (.L 5) (.L 8)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 8) (.L 4) (.L 5) (.L 6))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 8) (.L 4) (.L 5) (.L 8)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 8) (.L 4) (.L 5) (.L 6))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 9) (.L 4) (.L 5) (.L 9)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 9) (.L 4) (.L 5) (.L 6))) (.N (.N (.L 9) (.L 4) (.L 5) (.L 9)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 9) (.L 4) (.L 5) (.L 6))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)))))
private def it_pendBase_cut_k23p : T4 Nat := .N (.N (.N (.N (.N (.L 0) (.L 14) (.L 14) (.L 14)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 8) (.L 8) (.L 8) (.L 8)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 8) (.L 8) (.L 8) (.L 8)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 8) (.L 8) (.L 8) (.L 8)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3)))) (.N (.N (.N (.L 13) (.L 7) (.L 13) (.L 6)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 8) (.L 7) (.L 8) (.L 6)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3)))) (.N (.N (.N (.L 13) (.L 13) (.L 6) (.L 7)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 8) (.L 8) (.L 6) (.L 7)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 13) (.L 6) (.L 7) (.L 13)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 8) (.L 6) (.L 7) (.L 8)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3)) (.N (.L 3) (.L 3) (.L 3) (.L 3))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))))) (.N (.N (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)))) (.N (.N (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4)))) (.N (.N (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 12) (.L 6) (.L 7) (.L 17)) (.N (.L 10) (.L 6) (.L 7) (.L 10)) (.N (.L 15) (.L 6) (.L 7) (.L 11)) (.N (.L 9) (.L 6) (.L 7) (.L 9))) (.N (.N (.L 12) (.L 6) (.L 7) (.L 16)) (.N (.L 10) (.L 6) (.L 7) (.L 10)) (.N (.L 18) (.L 6) (.L 7) (.L 11)) (.N (.L 9) (.L 6) (.L 7) (.L 9))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))))) (.N (.N (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)))) (.N (.N (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5)))) (.N (.N (.N (.L 12) (.L 17) (.L 6) (.L 7)) (.N (.L 15) (.L 11) (.L 6) (.L 7)) (.N (.L 9) (.L 9) (.L 6) (.L 7)) (.N (.L 10) (.L 10) (.L 6) (.L 7))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 12) (.L 16) (.L 6) (.L 7)) (.N (.L 18) (.L 11) (.L 6) (.L 7)) (.N (.L 9) (.L 9) (.L 6) (.L 7)) (.N (.L 10) (.L 10) (.L 6) (.L 7))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4))) (.N (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))))) (.N (.N (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2))) (.N (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)) (.N (.L 2) (.L 2) (.L 2) (.L 2)))) (.N (.N (.N (.L 12) (.L 7) (.L 20) (.L 6)) (.N (.L 9) (.L 7) (.L 9) (.L 6)) (.N (.L 10) (.L 7) (.L 10) (.L 6)) (.N (.L 15) (.L 7) (.L 11) (.L 6))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 12) (.L 7) (.L 16) (.L 6)) (.N (.L 9) (.L 7) (.L 9) (.L 6)) (.N (.L 10) (.L 7) (.L 10) (.L 6)) (.N (.L 19) (.L 7) (.L 11) (.L 6)))) (.N (.N (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1))) (.N (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4)) (.N (.L 4) (.L 4) (.L 4) (.L 4))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)))) (.N (.N (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5))) (.N (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5)) (.N (.L 5) (.L 5) (.L 5) (.L 5))) (.N (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0)) (.N (.L 0) (.L 0) (.L 0) (.L 0))) (.N (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)) (.N (.L 1) (.L 1) (.L 1) (.L 1)))))
def surv_diamond : List (Nat × Nat × Nat × Nat) := [(0, 1, 0, 0), (0, 2, 0, 0), (0, 3, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0), (2, 0, 0, 0), (3, 0, 0, 0)]
def surv_k4 : List (Nat × Nat × Nat × Nat) := [(0, 0, 0, 1), (0, 0, 0, 2), (0, 0, 0, 3), (0, 0, 1, 0), (0, 0, 1, 2), (0, 0, 2, 0), (0, 0, 3, 0), (0, 1, 0, 0), (0, 2, 0, 0), (0, 2, 0, 2), (0, 2, 1, 0), (0, 2, 1, 2), (0, 3, 0, 0), (1, 0, 0, 0), (2, 0, 0, 0), (3, 0, 0, 0)]
def surv_k23p : List (Nat × Nat × Nat × Nat × Nat) := [(0, 0, 0, 0, 1), (0, 0, 0, 0, 2), (0, 0, 0, 0, 3), (0, 0, 0, 1, 0), (0, 0, 0, 2, 0), (0, 0, 0, 3, 0), (0, 0, 1, 0, 0), (0, 0, 2, 0, 0), (0, 0, 3, 0, 0), (0, 1, 0, 0, 0), (0, 2, 0, 0, 0), (0, 3, 0, 0, 0), (1, 0, 0, 0, 0), (2, 0, 0, 0, 0), (3, 0, 0, 0, 0)]
private def pl_stalled3_no_vz : List Wit := [.C2 2 3 [2, 1, 0, 3] [2, 1, 3], .Z [0, 2, 1], .Z [0, 3, 1, 2], .C3 0 2 [0, 2] [0, 3, 1, 2] [0, 1, 2], .C3 1 2 [1, 2] [1, 3, 0, 2] [1, 0, 2]]
private def pl_stalled3_with_vz : List Wit := [.Z [0, 2, 1], .Z [0, 2, 3, 1], .Z [0, 3, 1], .Z [0, 3, 2, 1], .Z [0, 3, 1, 2], .Z [0, 3, 2], .Z [1, 3, 2], .C3 0 1 [0, 1] [0, 2, 3, 1] [0, 3, 1], .C3 0 1 [0, 1] [0, 3, 2, 1] [0, 3, 1], .C3 0 2 [0, 2] [0, 1, 3, 2] [0, 3, 2], .C3 2 3 [2, 3] [2, 1, 0, 3] [2, 1, 3]]
private def pl_L1_surv_diamond : List Wit := [.C2 4 5 [4, 5] [4, 0, 3, 1, 5], .C2 4 5 [4, 5] [4, 0, 5], .Z [0, 4, 5, 1, 3], .Z [0, 5, 4], .C3 2 3 [2, 3] [2, 1, 5, 4, 0, 3] [2, 1, 3], .C3 2 4 [2, 0, 4] [2, 0, 3, 1, 5, 4] [2, 1, 5, 4], .C3 2 4 [2, 0, 4] [2, 0, 5, 4] [2, 1, 3, 0, 4], .C3 2 4 [2, 0, 5, 4] [2, 0, 4] [2, 1, 3, 0, 5, 4], .C3 2 4 [2, 1, 3, 0, 4] [2, 0, 4] [2, 0, 5, 4], .C3 2 4 [2, 1, 3, 0, 5, 4] [2, 0, 5, 4] [2, 0, 4], .C3 2 4 [2, 1, 5, 4] [2, 1, 3, 0, 4] [2, 0, 4], .C3 2 5 [2, 0, 4, 5] [2, 0, 5] [2, 1, 3, 0, 4, 5], .C3 2 5 [2, 1, 3, 0, 5] [2, 0, 5] [2, 0, 4, 5], .C3 2 5 [2, 1, 5] [2, 1, 3, 0, 4, 5] [2, 0, 4, 5]]
private def pl_L1_surv_k4 : List Wit := [.Z [0, 4, 5, 1], .Z [0, 4, 5, 1, 2, 3], .Z [0, 4, 5, 2], .C2 4 5 [4, 5] [4, 0, 5], .Z [0, 4, 5, 2, 3], .Z [0, 4, 5, 3, 2, 1], .Z [0, 4, 5, 3], .C3 1 3 [1, 3] [1, 2, 5, 4, 0, 3] [1, 2, 3], .C3 2 5 [2, 0, 4, 5] [2, 3, 0, 1, 5] [2, 1, 5], .Z [0, 5, 4], .C3 1 4 [1, 0, 4] [1, 2, 3, 5, 4] [1, 3, 5, 4], .C3 1 4 [1, 3, 5, 4] [1, 2, 3, 0, 4] [1, 0, 4], .C3 2 4 [2, 0, 4] [2, 1, 0, 3, 5, 4] [2, 3, 5, 4], .C3 2 5 [2, 1, 5] [2, 3, 0, 4, 5] [2, 0, 4, 5], .C3 1 4 [1, 0, 4] [1, 0, 5, 4] [1, 2, 3, 0, 4], .C3 1 4 [1, 0, 5, 4] [1, 0, 4] [1, 2, 3, 0, 5, 4], .C3 1 4 [1, 2, 3, 0, 4] [1, 0, 4] [1, 0, 5, 4], .C3 1 4 [1, 2, 3, 0, 5, 4] [1, 0, 5, 4] [1, 0, 4], .C3 1 5 [1, 0, 4, 5] [1, 0, 5] [1, 2, 3, 0, 4, 5], .C3 1 5 [1, 2, 3, 0, 5] [1, 0, 5] [1, 0, 4, 5], .C3 2 4 [2, 0, 4] [2, 3, 0, 1, 5, 4] [2, 3, 0, 4], .C3 2 4 [2, 1, 5, 4] [2, 3, 0, 4] [2, 0, 4], .C3 3 4 [3, 1, 5, 4] [3, 2, 1, 0, 4] [3, 0, 4]]
private def pl_L1_surv_k23p : List Wit := [.C2 5 6 [5, 6] [5, 0, 6], .Z [0, 5, 6, 1], .Z [0, 5, 6, 1, 4, 2], .Z [0, 5, 6, 2], .Z [0, 5, 6, 2, 4, 1], .Z [0, 5, 6, 3, 2], .Z [0, 5, 6, 3, 2, 4, 1], .Z [0, 5, 6, 4, 2], .Z [0, 5, 6, 4, 2, 3, 1], .C3 0 1 [0, 1] [0, 5, 6, 2, 4, 1] [0, 2, 4, 1], .C3 0 1 [0, 1] [0, 5, 6, 3, 2, 4, 1] [0, 2, 4, 1], .C3 0 1 [0, 1] [0, 5, 6, 4, 2, 3, 1] [0, 2, 4, 1], .C3 0 2 [0, 2] [0, 5, 6, 1, 4, 2] [0, 1, 4, 2], .Z [0, 6, 5], .C3 1 5 [1, 0, 5] [1, 0, 6, 5] [1, 4, 2, 0, 5], .C3 1 5 [1, 0, 5] [1, 4, 2, 0, 6, 5] [1, 0, 6, 5], .C3 1 5 [1, 0, 6, 5] [1, 0, 5] [1, 4, 2, 0, 6, 5], .C3 1 5 [1, 0, 6, 5] [1, 4, 2, 0, 5] [1, 0, 5], .C3 1 6 [1, 0, 6] [1, 0, 5, 6] [1, 4, 2, 0, 6], .C3 1 6 [1, 0, 6] [1, 4, 2, 0, 5, 6] [1, 0, 5, 6]]
private def pl_L2_surv_diamond : List Wit := [.Z [0, 4, 5, 6, 1, 3], .Z [0, 6, 5, 4], .Z [0, 4, 6, 1, 3], .Z [0, 6, 4], .C3 2 3 [2, 3] [2, 1, 6, 4, 0, 3] [2, 1, 3], .C3 2 5 [2, 0, 4, 5] [2, 1, 3, 0, 4, 6, 5] [2, 0, 4, 6, 5], .C3 2 5 [2, 0, 4, 6, 5] [2, 0, 4, 5] [2, 1, 3, 0, 4, 6, 5], .C3 2 5 [2, 1, 3, 0, 4, 6, 5] [2, 0, 4, 6, 5] [2, 0, 4, 5], .C3 2 5 [2, 0, 4, 5] [2, 0, 4, 6, 5] [2, 1, 3, 0, 4, 5], .C3 2 5 [2, 0, 4, 6, 5] [2, 1, 3, 0, 4, 5] [2, 0, 4, 5], .C3 2 5 [2, 1, 3, 0, 4, 5] [2, 0, 4, 5] [2, 0, 4, 6, 5], .C3 2 6 [2, 0, 4, 5, 6] [2, 0, 4, 6] [2, 1, 3, 0, 4, 5, 6], .C3 2 6 [2, 0, 4, 6] [2, 1, 3, 0, 4, 5, 6] [2, 0, 4, 5, 6], .C3 2 6 [2, 1, 3, 0, 4, 5, 6] [2, 0, 4, 5, 6] [2, 0, 4, 6], .C3 2 6 [2, 0, 4, 5, 6] [2, 1, 3, 0, 4, 6] [2, 0, 4, 6], .C3 2 6 [2, 0, 4, 6] [2, 0, 4, 5, 6] [2, 1, 3, 0, 4, 6], .C3 2 6 [2, 1, 3, 0, 4, 6] [2, 0, 4, 6] [2, 0, 4, 5, 6]]
private def pl_L2_surv_k4 : List Wit := [.Z [0, 4, 5, 6, 1], .Z [0, 4, 5, 6, 1, 2, 3], .Z [0, 4, 5, 6, 2], .Z [0, 4, 5, 6, 2, 3], .Z [0, 4, 5, 6, 3, 2, 1], .Z [0, 4, 5, 6, 3], .Z [0, 6, 4], .Z [0, 6, 5, 4], .C3 1 5 [1, 0, 4, 5] [1, 0, 4, 6, 5] [1, 2, 3, 0, 4, 5], .C3 1 5 [1, 0, 4, 5] [1, 2, 3, 0, 4, 6, 5] [1, 0, 4, 6, 5], .C3 1 5 [1, 0, 4, 6, 5] [1, 0, 4, 5] [1, 2, 3, 0, 4, 6, 5], .C3 1 5 [1, 0, 4, 6, 5] [1, 2, 3, 0, 4, 5] [1, 0, 4, 5], .C3 1 5 [1, 2, 3, 0, 4, 5] [1, 0, 4, 5] [1, 0, 4, 6, 5], .C3 1 5 [1, 2, 3, 0, 4, 6, 5] [1, 0, 4, 6, 5] [1, 0, 4, 5], .Z [0, 4, 6, 1], .Z [0, 4, 6, 1, 2, 3], .C3 1 6 [1, 0, 4, 5, 6] [1, 0, 4, 6] [1, 2, 3, 0, 4, 5, 6], .C3 1 6 [1, 0, 4, 5, 6] [1, 2, 3, 0, 4, 6] [1, 0, 4, 6], .C3 1 6 [1, 0, 4, 6] [1, 0, 4, 5, 6] [1, 2, 3, 0, 4, 6], .C3 1 6 [1, 0, 4, 6] [1, 2, 3, 0, 4, 5, 6] [1, 0, 4, 5, 6], .C3 1 6 [1, 2, 3, 0, 4, 5, 6] [1, 0, 4, 5, 6] [1, 0, 4, 6], .C3 1 6 [1, 2, 3, 0, 4, 6] [1, 0, 4, 6] [1, 0, 4, 5, 6], .C3 2 4 [2, 1, 6, 4] [2, 3, 0, 4] [2, 0, 4], .C3 2 4 [2, 0, 4] [2, 3, 0, 1, 6, 4] [2, 3, 0, 4], .C3 2 5 [2, 3, 0, 4, 5] [2, 1, 6, 5] [2, 0, 4, 6, 5], .C3 2 5 [2, 3, 0, 4, 5] [2, 1, 6, 5] [2, 3, 0, 4, 6, 5]]
private def pl_L2_surv_k23p : List Wit := [.C3 1 6 [1, 0, 5, 6] [1, 0, 5, 7, 6] [1, 4, 2, 0, 5, 6], .C3 1 6 [1, 0, 5, 6] [1, 4, 2, 0, 5, 7, 6] [1, 0, 5, 7, 6], .C3 1 6 [1, 0, 5, 7, 6] [1, 0, 5, 6] [1, 4, 2, 0, 5, 7, 6], .C3 1 6 [1, 0, 5, 7, 6] [1, 4, 2, 0, 5, 6] [1, 0, 5, 6], .C3 1 6 [1, 4, 2, 0, 5, 6] [1, 0, 5, 6] [1, 0, 5, 7, 6], .C3 1 6 [1, 4, 2, 0, 5, 7, 6] [1, 0, 5, 7, 6] [1, 0, 5, 6], .Z [0, 5, 6, 7, 1], .Z [0, 5, 6, 7, 1, 4, 2], .C3 1 7 [1, 0, 5, 6, 7] [1, 0, 5, 7] [1, 4, 2, 0, 5, 6, 7], .C3 1 7 [1, 0, 5, 6, 7] [1, 4, 2, 0, 5, 7] [1, 0, 5, 7], .C3 1 7 [1, 0, 5, 7] [1, 0, 5, 6, 7] [1, 4, 2, 0, 5, 7], .C3 1 7 [1, 0, 5, 7] [1, 4, 2, 0, 5, 6, 7] [1, 0, 5, 6, 7], .C3 1 7 [1, 4, 2, 0, 5, 6, 7] [1, 0, 5, 6, 7] [1, 0, 5, 7], .C3 1 7 [1, 4, 2, 0, 5, 7] [1, 0, 5, 7] [1, 0, 5, 6, 7], .Z [0, 5, 7, 1], .Z [0, 5, 7, 1, 4, 2], .C3 0 2 [0, 2] [0, 5, 7, 1, 4, 2] [0, 1, 4, 2]]
private def pl_subdiv_diamond : List Wit := [.C2 0 4 [0, 3, 1, 2, 4] [0, 3, 4], .C3 0 4 [0, 2, 4] [0, 2, 1, 3, 4] [0, 3, 4], .C3 0 4 [0, 4] [0, 2, 1, 3, 4] [0, 2, 3, 4], .C3 0 4 [0, 4] [0, 3, 1, 2, 4] [0, 3, 2, 4], .C3 1 4 [1, 4] [1, 2, 0, 3, 4] [1, 2, 3, 4], .C3 1 4 [1, 4] [1, 3, 0, 2, 4] [1, 3, 2, 4], .C3 2 4 [2, 0, 4] [2, 1, 3, 4] [2, 3, 4], .C3 2 4 [2, 1, 4] [2, 0, 3, 4] [2, 3, 4], .C3 2 4 [2, 4] [2, 0, 3, 1, 4] [2, 3, 1, 4], .C3 2 4 [2, 4] [2, 1, 3, 0, 4] [2, 3, 0, 4], .C3 3 4 [3, 0, 4] [3, 1, 2, 4] [3, 2, 4], .C3 3 4 [3, 1, 4] [3, 0, 2, 4] [3, 2, 4], .C3 3 4 [3, 4] [3, 0, 2, 1, 4] [3, 2, 1, 4], .C3 3 4 [3, 4] [3, 1, 2, 0, 4] [3, 2, 0, 4]]
private def pl_subdiv_k4 : List Wit := [.C3 0 4 [0, 1, 4] [0, 1, 2, 3, 4] [0, 3, 4], .C3 0 4 [0, 1, 4] [0, 3, 2, 4] [0, 2, 4], .C3 0 4 [0, 3, 4] [0, 1, 2, 4] [0, 2, 4], .C3 0 4 [0, 3, 4] [0, 3, 2, 1, 4] [0, 1, 4], .C3 0 4 [0, 4] [0, 1, 2, 3, 4] [0, 2, 3, 4], .C3 0 4 [0, 4] [0, 3, 2, 1, 4] [0, 3, 1, 4], .C3 1 4 [1, 0, 4] [1, 0, 3, 2, 4] [1, 2, 4], .C3 1 4 [1, 0, 4] [1, 2, 3, 4] [1, 3, 4], .C3 1 4 [1, 2, 4] [1, 2, 3, 0, 4] [1, 0, 4], .C3 1 4 [1, 4] [1, 0, 3, 2, 4] [1, 3, 2, 4], .C3 1 4 [1, 4] [1, 2, 3, 0, 4] [1, 3, 0, 4], .C3 2 4 [2, 1, 4] [2, 3, 0, 4] [2, 0, 4], .C3 2 4 [2, 4] [2, 1, 0, 3, 4] [2, 1, 3, 4], .C3 2 4 [2, 4] [2, 3, 0, 1, 4] [2, 3, 1, 4], .C3 3 4 [3, 4] [3, 0, 1, 2, 4] [3, 1, 2, 4], .C3 3 4 [3, 4] [3, 2, 1, 0, 4] [3, 2, 0, 4]]
private def pl_subdiv_k23p : List Wit := [.C2 0 5 [0, 2, 4, 1, 3, 5] [0, 2, 4, 5], .C2 0 5 [0, 5] [0, 1, 4, 2, 5], .C2 0 5 [0, 5] [0, 2, 4, 1, 5], .C3 0 5 [0, 1, 3, 5] [0, 1, 4, 2, 5] [0, 2, 5], .C3 0 5 [0, 1, 4, 5] [0, 1, 3, 2, 5] [0, 2, 5], .C3 0 5 [0, 1, 5] [0, 1, 3, 2, 4, 5] [0, 2, 4, 5], .C3 0 5 [0, 1, 5] [0, 1, 4, 2, 3, 5] [0, 2, 3, 5], .C3 0 5 [0, 2, 3, 5] [0, 2, 3, 1, 4, 5] [0, 2, 4, 5], .C3 0 5 [0, 2, 3, 5] [0, 2, 4, 1, 5] [0, 1, 5], .C3 0 5 [0, 2, 4, 5] [0, 2, 3, 1, 5] [0, 1, 5], .C3 0 5 [0, 2, 5] [0, 2, 3, 1, 4, 5] [0, 1, 4, 5], .C3 0 5 [0, 2, 5] [0, 2, 4, 1, 3, 5] [0, 1, 3, 5], .C3 3 5 [3, 1, 5] [3, 1, 4, 2, 0, 5] [3, 2, 0, 5], .C3 3 5 [3, 2, 5] [3, 2, 4, 1, 0, 5] [3, 1, 0, 5], .C3 3 5 [3, 5] [3, 1, 4, 2, 5] [3, 4, 2, 5], .C3 3 5 [3, 5] [3, 2, 4, 1, 5] [3, 4, 1, 5], .C3 4 5 [4, 5] [4, 1, 3, 2, 5] [4, 3, 2, 5], .C3 4 5 [4, 5] [4, 2, 3, 1, 5] [4, 3, 1, 5]]
private def pl_step3bi_diamond : List Wit := [.Z [2, 4, 3], .Z [0, 4, 2], .Z [1, 4, 2], .Z [0, 4, 3], .Z [1, 4, 3], .Z [0, 3, 4, 2], .Z [0, 4, 1, 2], .Z [0, 4, 1, 3], .Z [1, 3, 4, 2], .C3 0 4 [0, 4] [0, 2, 1, 3, 4] [0, 2, 3, 4], .C3 0 4 [0, 4] [0, 3, 1, 2, 4] [0, 3, 2, 4], .C3 1 4 [1, 4] [1, 2, 0, 3, 4] [1, 2, 3, 4], .C3 1 4 [1, 4] [1, 3, 0, 2, 4] [1, 3, 2, 4], .Z [0, 3, 1, 4, 2], .Z [0, 4, 2, 1, 3], .Z [0, 3, 4, 1, 2], .Z [0, 4, 3, 1, 2], .C3 0 1 [0, 4, 1] [0, 2, 3, 4, 1] [0, 2, 1], .C3 0 1 [0, 4, 1] [0, 3, 2, 4, 1] [0, 3, 1], .C3 0 1 [0, 4, 1] [0, 4, 2, 3, 1] [0, 3, 1], .C3 0 1 [0, 4, 1] [0, 4, 3, 2, 1] [0, 2, 1], .C3 0 2 [0, 4, 3, 2] [0, 4, 2] [0, 4, 3, 1, 2], .C3 0 3 [0, 4, 2, 3] [0, 4, 3] [0, 4, 2, 1, 3], .C3 1 2 [1, 4, 3, 2] [1, 4, 2] [1, 4, 3, 0, 2], .C3 1 3 [1, 4, 2, 3] [1, 4, 3] [1, 4, 2, 0, 3], .C3 2 3 [2, 3] [2, 0, 4, 1, 3] [2, 0, 3], .C3 2 3 [2, 3] [2, 0, 4, 1, 3] [2, 1, 3], .C3 2 3 [2, 3] [2, 1, 4, 0, 3] [2, 0, 3], .C3 2 3 [2, 3] [2, 1, 4, 0, 3] [2, 1, 3], .C3 2 4 [2, 4] [2, 0, 3, 1, 4] [2, 1, 4], .C3 2 4 [2, 4] [2, 1, 3, 0, 4] [2, 0, 4]]
private def pl_step3bi_k4 : List Wit := [.Z [0, 4, 1], .Z [2, 4, 3], .Z [0, 4, 2], .Z [1, 4, 3], .Z [0, 4, 3], .Z [1, 4, 2], .Z [0, 3, 2, 4, 1], .Z [0, 3, 4, 1], .Z [0, 4, 2, 1], .Z [0, 4, 2, 3], .Z [0, 4, 3, 2, 1], .Z [1, 4, 3, 2], .Z [0, 3, 4, 2, 1], .Z [0, 4, 1, 2, 3], .C3 0 2 [0, 2] [0, 1, 4, 3, 2] [0, 1, 2], .C3 0 2 [0, 2] [0, 1, 4, 3, 2] [0, 3, 2], .C3 0 2 [0, 2] [0, 3, 4, 1, 2] [0, 1, 2], .C3 0 2 [0, 2] [0, 3, 4, 1, 2] [0, 3, 2], .C3 1 3 [1, 3] [1, 0, 4, 2, 3] [1, 0, 3], .C3 1 3 [1, 3] [1, 0, 4, 2, 3] [1, 2, 3], .C3 1 3 [1, 3] [1, 2, 4, 0, 3] [1, 0, 3], .C3 1 3 [1, 3] [1, 2, 4, 0, 3] [1, 2, 3], .C3 0 4 [0, 4] [0, 1, 2, 3, 4] [0, 3, 4], .C3 0 4 [0, 4] [0, 3, 2, 1, 4] [0, 1, 4], .C3 1 4 [1, 4] [1, 0, 3, 2, 4] [1, 2, 4], .C3 1 4 [1, 4] [1, 2, 3, 0, 4] [1, 0, 4]]
private def pl_step3bi_k23p : List Wit := [.Z [0, 2, 5, 1], .Z [1, 5, 2, 3], .Z [3, 5, 4], .Z [1, 5, 3], .Z [2, 5, 3], .Z [0, 5, 4, 1], .Z [0, 5, 4, 1, 3, 2], .C3 3 4 [3, 4] [3, 1, 5, 2, 4] [3, 2, 4], .Z [0, 5, 1], .Z [1, 5, 4], .Z [0, 5, 3, 1], .Z [0, 5, 3, 1, 4, 2], .Z [2, 5, 4], .Z [0, 5, 3, 2], .Z [0, 5, 3, 2, 4, 1], .Z [0, 5, 4, 2], .Z [0, 5, 4, 2, 3, 1], .Z [1, 4, 5, 3], .Z [1, 5, 2, 4], .Z [2, 4, 5, 3], .Z [0, 5, 2], .Z [1, 4, 2, 5, 3], .Z [1, 5, 3, 2, 4], .C3 0 1 [0, 1] [0, 5, 4, 2, 3, 1] [0, 5, 4, 1], .Z [1, 5, 4, 2, 3], .C3 0 1 [0, 1] [0, 2, 3, 5, 4, 1] [0, 2, 3, 1], .C3 0 1 [0, 1] [0, 2, 3, 5, 4, 1] [0, 2, 4, 1], .C3 0 1 [0, 1] [0, 2, 4, 5, 3, 1] [0, 2, 3, 1], .C3 0 1 [0, 1] [0, 2, 4, 5, 3, 1] [0, 2, 4, 1], .C3 3 4 [3, 4] [3, 1, 5, 2, 4] [3, 1, 4], .C3 3 4 [3, 4] [3, 2, 5, 1, 4] [3, 1, 4], .C3 3 4 [3, 4] [3, 2, 5, 1, 4] [3, 2, 4], .Z [0, 5, 1, 3, 2], .Z [0, 5, 1, 4, 2], .Z [0, 5, 2, 3, 1], .Z [0, 5, 2, 4, 1], .Z [1, 4, 5, 2, 3], .C3 0 1 [0, 1] [0, 5, 2, 3, 1] [0, 5, 4, 1], .C3 0 1 [0, 1] [0, 5, 2, 4, 1] [0, 5, 3, 1], .C3 0 1 [0, 1] [0, 5, 3, 2, 4, 1] [0, 5, 1], .C3 0 1 [0, 1] [0, 5, 3, 2, 4, 1] [0, 5, 3, 1], .C3 0 1 [0, 1] [0, 5, 4, 2, 3, 1] [0, 5, 1], .C3 0 1 [0, 5, 1] [0, 5, 2, 4, 1] [0, 2, 4, 1], .C3 0 1 [0, 5, 1] [0, 5, 3, 2, 4, 1] [0, 5, 3, 1], .C3 0 1 [0, 5, 1] [0, 5, 4, 2, 3, 1] [0, 5, 4, 1], .C3 0 2 [0, 5, 2] [0, 5, 1, 4, 2] [0, 1, 4, 2], .C3 0 3 [0, 1, 4, 2, 3] [0, 1, 3] [0, 5, 1, 3], .C3 0 3 [0, 2, 4, 1, 3] [0, 2, 3] [0, 5, 2, 3], .C3 3 5 [3, 5] [3, 1, 4, 2, 5] [3, 2, 5], .C3 3 5 [3, 5] [3, 2, 4, 1, 5] [3, 1, 5]]
private def pl_step3bii_5vert : List Wit := [.Z [0, 2, 3, 4, 1], .Z [1, 4, 3], .Z [0, 2, 4, 1], .Z [0, 2, 4, 3, 1], .Z [2, 4, 3], .Z [0, 3, 4, 1], .Z [0, 3, 4, 2], .C3 1 4 [1, 4] [1, 0, 2, 3, 4] [1, 3, 4], .Z [0, 3, 1, 4, 2], .C3 0 4 [0, 3, 4] [0, 2, 3, 1, 4] [0, 2, 4], .C3 1 2 [1, 3, 2] [1, 4, 3, 0, 2] [1, 4, 2]]
private def pl_deg2_tri_diamond_w0 : List Wit := [.Z [0, 4, 5, 1, 3], .Z [0, 4, 6, 5, 1, 3], .C3 0 4 [0, 4] [0, 3, 1, 5, 6, 4] [0, 3, 1, 5, 4], .C3 0 5 [0, 3, 1, 5] [0, 4, 6, 5] [0, 4, 5], .C3 1 4 [1, 3, 0, 4] [1, 5, 6, 4] [1, 5, 4], .C3 1 5 [1, 5] [1, 3, 0, 4, 6, 5] [1, 3, 0, 4, 5]]

-- Well-formedness check for ALL 31 pools (checked once!)
private def allPoolsWF : Bool :=
  pt_L0_cut_diamond.all (witWF 5 4) &&
  pt_L0_sin_diamond.all (witWFNoP2 5 4) &&
  pt_L0_d3_diamond.all (witWFNoP2 5 4) &&
  pt_L0_cut_k4.all (witWF 5 4) &&
  pt_L0_sin_k4.all (witWFNoP2 5 4) &&
  pt_L0_d3_k4.all (witWFNoP2 5 4) &&
  pt_L0_cut_k23p.all (witWF 6 5) &&
  pt_L0_sin_k23p.all (witWFNoP2 6 5) &&
  pt_L0_d3_k23p.all (witWFNoP2 6 5) &&
  pt_pendBase_sin_diamond.all (witWFNoP2 5 4) &&
  pt_pendBase_cut_diamond.all (witWF 5 4) &&
  pt_pendBase_sin_k4.all (witWFNoP2 5 4) &&
  pt_pendBase_cut_k4.all (witWF 5 4) &&
  pt_pendBase_sin_k23p.all (witWFNoP2 6 5) &&
  pt_pendBase_cut_k23p.all (witWF 6 5) &&
  pl_stalled3_no_vz.all (witWFNoP2 4 3) &&
  pl_stalled3_with_vz.all (witWFNoP2 4 3) &&
  pl_L1_surv_diamond.all (witWFNoP2 6 5) &&
  pl_L1_surv_k4.all (witWFNoP2 6 5) &&
  pl_L1_surv_k23p.all (witWFNoP2 7 6) &&
  pl_L2_surv_diamond.all (witWFNoP2 7 6) &&
  pl_L2_surv_k4.all (witWFNoP2 7 6) &&
  pl_L2_surv_k23p.all (witWFNoP2 8 7) &&
  pl_subdiv_diamond.all (witWFNoP2 5 4) &&
  pl_subdiv_k4.all (witWFNoP2 5 4) &&
  pl_subdiv_k23p.all (witWFNoP2 6 5) &&
  pl_step3bi_diamond.all (witWFNoP2 5 4) &&
  pl_step3bi_k4.all (witWFNoP2 5 4) &&
  pl_step3bi_k23p.all (witWFNoP2 6 5) &&
  pl_step3bii_5vert.all (witWFNoP2 5 4) &&
  pl_deg2_tri_diamond_w0.all (witWFNoP2 7 6)

def chk_L0_cut_diamond : Bool :=
  all4 fun p0 => all4 fun p1 => all4 fun p2 => all4 fun p3 =>
    !any4nz p0 p1 p2 p3 ||
    fastCheck (adjAddV4 (adjDiamond 1) p0 p1 p2 p3) (mCut4 degDiamond p0 p1 p2 p3)
      (pt_L0_cut_diamond.get3 (it_L0_cut_diamond.get4 p0 p1 p2 p3))

def chk_L0_sin_diamond : Bool :=
  all4 fun p0 => all4 fun p1 => all4 fun p2 => all4 fun p3 =>
    !any4nz p0 p1 p2 p3 ||
    (Nat.beq (nz p0 + nz p1 + nz p2 + nz p3) 1 && (!Nat.beq p0 0 || !Nat.beq p1 0)) ||
    (Nat.beq p0 1 && Nat.beq p1 1 && Nat.beq p2 0 && Nat.beq p3 0) ||
    fastCheck (adjAddV4 (adjDiamond 1) p0 p1 p2 p3) (mSin4 degDiamond p0 p1 p2 p3)
      (pt_L0_sin_diamond.get3 (it_L0_sin_diamond.get4 p0 p1 p2 p3))

def chk_L0_d3_diamond : Bool :=
  all4 fun p0 => all4 fun p1 => all4 fun p2 => all4 fun p3 =>
    !Nat.beq (nz p0 + nz p1 + nz p2 + nz p3) 3 ||
    fastCheck (adjAddV4 (adjDiamond 1) p0 p1 p2 p3) (mD3_4 degDiamond p0 p1 p2 p3)
      (pt_L0_d3_diamond.get3 (it_L0_d3_diamond.get4 p0 p1 p2 p3))

def chk_L0_cut_k4 : Bool :=
  all4 fun p0 => all4 fun p1 => all4 fun p2 => all4 fun p3 =>
    !any4nz p0 p1 p2 p3 ||
    fastCheck (adjAddV4 adjK4 p0 p1 p2 p3) (mCut4 degK4 p0 p1 p2 p3)
      (pt_L0_cut_k4.get3 (it_L0_cut_k4.get4 p0 p1 p2 p3))

def chk_L0_sin_k4 : Bool :=
  all4 fun p0 => all4 fun p1 => all4 fun p2 => all4 fun p3 =>
    !any4nz p0 p1 p2 p3 ||
    Nat.beq (nz p0 + nz p1 + nz p2 + nz p3) 1 ||
    fastCheck (adjAddV4 adjK4 p0 p1 p2 p3) (mSin4 degK4 p0 p1 p2 p3)
      (pt_L0_sin_k4.get3 (it_L0_sin_k4.get4 p0 p1 p2 p3))

def chk_L0_d3_k4 : Bool :=
  all4 fun p0 => all4 fun p1 => all4 fun p2 => all4 fun p3 =>
    !Nat.beq (nz p0 + nz p1 + nz p2 + nz p3) 3 ||
    fastCheck (adjAddV4 adjK4 p0 p1 p2 p3) (mD3_4 degK4 p0 p1 p2 p3)
      (pt_L0_d3_k4.get3 (it_L0_d3_k4.get4 p0 p1 p2 p3))

def chk_L0_cut_k23p : Bool :=
  all4 fun p0 => all4 fun p1 => all4 fun p2 => all4 fun p3 => all4 fun p4 =>
    !any5nz p0 p1 p2 p3 p4 ||
    fastCheck (adjAddV5 adjK23p p0 p1 p2 p3 p4) (mCut5 degK23p p0 p1 p2 p3 p4)
      (pt_L0_cut_k23p.get3 (it_L0_cut_k23p.get5 p0 p1 p2 p3 p4))

def chk_L0_sin_k23p : Bool :=
  all4 fun p0 => all4 fun p1 => all4 fun p2 => all4 fun p3 => all4 fun p4 =>
    !any5nz p0 p1 p2 p3 p4 ||
    (!Nat.beq p0 0 && Nat.beq p1 0 && Nat.beq p2 0 && Nat.beq p3 0 && Nat.beq p4 0) ||
    fastCheck (adjAddV5 adjK23p p0 p1 p2 p3 p4) (mSin5 degK23p p0 p1 p2 p3 p4)
      (pt_L0_sin_k23p.get3 (it_L0_sin_k23p.get5 p0 p1 p2 p3 p4))

def chk_L0_d3_k23p : Bool :=
  all4 fun p0 => all4 fun p1 => all4 fun p2 => all4 fun p3 => all4 fun p4 =>
    !Nat.beq (nz p0 + nz p1 + nz p2 + nz p3 + nz p4) 3 ||
    fastCheck (adjAddV5 adjK23p p0 p1 p2 p3 p4) (mD3_5 degK23p p0 p1 p2 p3 p4)
      (pt_L0_d3_k23p.get3 (it_L0_d3_k23p.get5 p0 p1 p2 p3 p4))

def chk_pendBase_sin_diamond : Bool :=
  all4 fun p0 => all4 fun p1 => all4 fun p2 => all4 fun p3 =>
    !any4nz p0 p1 p2 p3 || surv_diamond.contains (p0, p1, p2, p3) ||
    fastCheck (adjAddV4 (adjDiamond 1) p0 p1 p2 p3) (mPend4 degDiamond p0 p1 p2 p3 2)
      (pt_pendBase_sin_diamond.get3 (it_pendBase_sin_diamond.get4 p0 p1 p2 p3))

def chk_pendBase_cut_diamond : Bool :=
  all4 fun p0 => all4 fun p1 => all4 fun p2 => all4 fun p3 =>
    !any4nz p0 p1 p2 p3 ||
    fastCheck (adjAddV4 (adjDiamond 1) p0 p1 p2 p3) (mPend4 degDiamond p0 p1 p2 p3 0)
      (pt_pendBase_cut_diamond.get3 (it_pendBase_cut_diamond.get4 p0 p1 p2 p3))

def chk_pendBase_sin_k4 : Bool :=
  all4 fun p0 => all4 fun p1 => all4 fun p2 => all4 fun p3 =>
    !any4nz p0 p1 p2 p3 || surv_k4.contains (p0, p1, p2, p3) ||
    fastCheck (adjAddV4 adjK4 p0 p1 p2 p3) (mPend4 degK4 p0 p1 p2 p3 2)
      (pt_pendBase_sin_k4.get3 (it_pendBase_sin_k4.get4 p0 p1 p2 p3))

def chk_pendBase_cut_k4 : Bool :=
  all4 fun p0 => all4 fun p1 => all4 fun p2 => all4 fun p3 =>
    !any4nz p0 p1 p2 p3 ||
    (Nat.beq p0 0 && Nat.beq p1 2 && Nat.beq p2 1 && Nat.beq p3 2) ||
    fastCheck (adjAddV4 adjK4 p0 p1 p2 p3) (mPend4 degK4 p0 p1 p2 p3 0)
      (pt_pendBase_cut_k4.get3 (it_pendBase_cut_k4.get4 p0 p1 p2 p3))

def chk_pendBase_sin_k23p : Bool :=
  all4 fun p0 => all4 fun p1 => all4 fun p2 => all4 fun p3 => all4 fun p4 =>
    !any5nz p0 p1 p2 p3 p4 || surv_k23p.contains (p0, p1, p2, p3, p4) ||
    fastCheck (adjAddV5 adjK23p p0 p1 p2 p3 p4) (mPend5 degK23p p0 p1 p2 p3 p4 2)
      (pt_pendBase_sin_k23p.get3 (it_pendBase_sin_k23p.get5 p0 p1 p2 p3 p4))

def chk_pendBase_cut_k23p : Bool :=
  all4 fun p0 => all4 fun p1 => all4 fun p2 => all4 fun p3 => all4 fun p4 =>
    !any5nz p0 p1 p2 p3 p4 ||
    fastCheck (adjAddV5 adjK23p p0 p1 p2 p3 p4) (mPend5 degK23p p0 p1 p2 p3 p4 0)
      (pt_pendBase_cut_k23p.get3 (it_pendBase_cut_k23p.get5 p0 p1 p2 p3 p4))

def chk_stalled3_no_vz : Bool :=
  all3 fun xy => all3 fun xz => all3 fun yz =>
    (Nat.beq xy 0 && Nat.beq xz 1 && Nat.beq yz 1) ||
    pl_stalled3_no_vz.any (fastCheck (adjStalled3 xy xz yz 0) (fun i => if Nat.blt i 2 then 1 else 2))

def chk_stalled3_with_vz : Bool :=
  all3 fun xy => all3 fun xz => all3 fun yz => all3 fun vz =>
    (Nat.beq xy 0 && Nat.beq xz 1 && Nat.beq yz 1 && Nat.beq vz 0) ||
    pl_stalled3_with_vz.any (fastCheck (adjStalled3 xy xz yz (vz + 1)) (fun _ => 1))

def chk_L1_surv_diamond : Bool :=
  surv_diamond.all fun (p0, p1, p2, p3) =>
    all3 fun er => all3 fun ev =>
      pl_L1_surv_diamond.any (fastCheck (adjL1_4 (adjDiamond 1) p0 p1 p2 p3 (er + 1) (ev + 1))
        (mL1_4 degDiamond p0 p1 p2 p3))

def chk_L1_surv_k4 : Bool :=
  surv_k4.all fun (p0, p1, p2, p3) =>
    all3 fun er => all3 fun ev =>
      pl_L1_surv_k4.any (fastCheck (adjL1_4 adjK4 p0 p1 p2 p3 (er + 1) (ev + 1))
        (mL1_4 degK4 p0 p1 p2 p3))

def chk_L1_surv_k23p : Bool :=
  surv_k23p.all fun (p0, p1, p2, p3, p4) =>
    all3 fun er => all3 fun ev =>
      pl_L1_surv_k23p.any (fastCheck (adjL1_5 adjK23p p0 p1 p2 p3 p4 (er + 1) (ev + 1))
        (mL1_5 degK23p p0 p1 p2 p3 p4))

def chk_L2_surv_diamond : Bool :=
  ((0, 0, 0, 0) :: surv_diamond).all fun (p0, p1, p2, p3) =>
    all3 fun wt => all3 fun wpl => all3 fun wvp =>
      Nat.beq ((wvp + wpl) % 3) 0 ||
      pl_L2_surv_diamond.any (fastCheck (adjL2_4 (adjDiamond 1) p0 p1 p2 p3 wt wpl wvp)
        (mL2_4 degDiamond p0 p1 p2 p3))

def chk_L2_surv_k4 : Bool :=
  ((0, 0, 0, 0) :: surv_k4).all fun (p0, p1, p2, p3) =>
    all3 fun wt => all3 fun wpl => all3 fun wvp =>
      Nat.beq ((wvp + wpl) % 3) 0 ||
      pl_L2_surv_k4.any (fastCheck (adjL2_4 adjK4 p0 p1 p2 p3 wt wpl wvp)
        (mL2_4 degK4 p0 p1 p2 p3))

def chk_L2_surv_k23p : Bool :=
  ((0, 0, 0, 0, 0) :: surv_k23p).all fun (p0, p1, p2, p3, p4) =>
    all3 fun wt => all3 fun wpl => all3 fun wvp =>
      Nat.beq ((wvp + wpl) % 3) 0 ||
      pl_L2_surv_k23p.any (fastCheck (adjL2_5 adjK23p p0 p1 p2 p3 p4 wt wpl wvp)
        (mL2_5 degK23p p0 p1 p2 p3 p4))

def edgesDiamond : List (Nat × Nat × Nat) := [(2,3,0), (0,2,1), (0,3,1), (1,2,1), (1,3,1)]
def edgesK4 : List (Nat × Nat × Nat) := [(0,2,0), (1,3,0), (0,1,1), (1,2,1), (2,3,1), (3,0,1)]
def edgesK23p : List (Nat × Nat × Nat) := [(0,1,0), (0,2,0), (3,4,0), (1,3,1), (1,4,1), (2,3,1), (2,4,1)]

def chk_subdiv_diamond : Bool :=
  edgesDiamond.all fun (u, v, ew) => all3 fun w1 =>
    let w2 := (ew + 3 - w1) % 3
    pl_subdiv_diamond.any (fastCheck (adjSubdiv 4 (adjDiamond 1) u v w1 w2)
      (fun i => if Nat.blt i 4 then 4 - degDiamond i else 2))

def chk_subdiv_k4 : Bool :=
  edgesK4.all fun (u, v, ew) => all3 fun w1 =>
    (Nat.beq ew 0 && Nat.beq w1 0) ||
    let w2 := (ew + 3 - w1) % 3
    pl_subdiv_k4.any (fastCheck (adjSubdiv 4 adjK4 u v w1 w2)
      (fun i => if Nat.blt i 4 then 1 else 2))

def chk_subdiv_k23p : Bool :=
  edgesK23p.all fun (u, v, ew) => all3 fun w1 =>
    let w2 := (ew + 3 - w1) % 3
    pl_subdiv_k23p.any (fastCheck (adjSubdiv 5 adjK23p u v w1 w2)
      (fun i => if Nat.blt i 5 then 4 - degK23p i else 2))

def chk_step3bi_diamond : Bool :=
  edgesDiamond.all fun (y, z, ew) => all4 fun x =>
    Nat.beq x y || Nat.beq x z ||
    all3 fun wy => all3 fun wx =>
      let wz := (ew + 3 - wy) % 3
      pl_step3bi_diamond.any (fastCheck (adjStep3bi 4 (adjDiamond 1) y z x wy wz wx)
        (fun i => if Nat.blt i 4 then 4 - degDiamond i - (if Nat.beq i x then 1 else 0) else 1))

def chk_step3bi_k4 : Bool :=
  edgesK4.all fun (y, z, ew) => all4 fun x =>
    Nat.beq x y || Nat.beq x z ||
    all3 fun wy => all3 fun wx =>
      let wz := (ew + 3 - wy) % 3
      pl_step3bi_k4.any (fastCheck (adjStep3bi 4 adjK4 y z x wy wz wx)
        (fun i => if Nat.blt i 4 then 1 - (if Nat.beq i x then 1 else 0) else 1))

def chk_step3bi_k23p : Bool :=
  edgesK23p.all fun (y, z, ew) => [0, 1, 2, 3, 4].all fun x =>
    Nat.beq x y || Nat.beq x z ||
    all3 fun wy => all3 fun wx =>
      let wz := (ew + 3 - wy) % 3
      pl_step3bi_k23p.any (fastCheck (adjStep3bi 5 adjK23p y z x wy wz wx)
        (fun i => if Nat.blt i 5 then 4 - degK23p i - (if Nat.beq i x then 1 else 0) else 1))

def triples3bii : List (Nat × Nat × Nat) := [(0,1,1), (1,0,0), (1,0,2), (1,2,0), (2,1,1)]

def chk_step3bii_5vert : Bool :=
  triples3bii.all fun (ez, ex, ey) =>
    all3 fun wx => all3 fun wy => all3 fun wz =>
      pl_step3bii_5vert.any (fastCheck (adj5vert ez ex ey wx wy wz)
        (fun i => if Nat.beq i 3 then 0 else 1))

def chk_deg2_tri_diamond_w0 : Bool :=
  [1, 2].all fun cc =>
    all3 fun wpp => all3 fun wqq =>
      pl_deg2_tri_diamond_w0.any (fastCheck (adjDeg2TriD cc wpp wqq)
        (fun i => match i with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 2))

-- 4 balanced kernel check groups (round-robin, no Elab.async false!)
private theorem grpChk0 :
    allPoolsWF = true ∧ chk_L0_cut_k23p = true ∧ chk_L0_cut_diamond = true ∧
    chk_L0_sin_diamond = true ∧ chk_L0_d3_diamond = true ∧ chk_stalled3_no_vz = true ∧
    chk_stalled3_with_vz = true ∧ chk_subdiv_diamond = true ∧ chk_subdiv_k4 = true ∧
    chk_subdiv_k23p = true := by
  decide +kernel

private theorem grpChk1 :
    chk_L0_sin_k23p = true ∧ chk_L0_d3_k23p = true ∧ chk_L0_cut_k4 = true ∧
    chk_L0_sin_k4 = true ∧ chk_L0_d3_k4 = true ∧ chk_L1_surv_diamond = true ∧
    chk_L1_surv_k4 = true ∧ chk_L1_surv_k23p = true := by
  decide +kernel

private theorem grpChk2 :
    chk_pendBase_sin_k23p = true ∧ chk_pendBase_sin_diamond = true ∧
    chk_pendBase_sin_k4 = true ∧ chk_L2_surv_diamond = true ∧
    chk_L2_surv_k4 = true ∧ chk_L2_surv_k23p = true := by
  decide +kernel

private theorem grpChk3 :
    chk_pendBase_cut_k23p = true ∧ chk_pendBase_cut_diamond = true ∧
    chk_pendBase_cut_k4 = true ∧ chk_step3bi_diamond = true ∧
    chk_step3bi_k4 = true ∧ chk_step3bi_k23p = true ∧
    chk_step3bii_5vert = true ∧ chk_deg2_tri_diamond_w0 = true := by
  decide +kernel

end FiniteTables


/-! ### Section 4: 5-State Deficit Configurations, Soundness, and Core Lifting Lemmas -/

section FiveStateCore

variable {n : ℕ}

noncomputable def defM (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (u : Fin n) : ℕ :=
  4 - degU G U u

def ConfigA (U : Finset (Fin n)) (m : Fin n → ℕ) : Prop :=
  ∃ x ∈ U, 4 ≤ m x

def ConfigB (U : Finset (Fin n)) (m : Fin n → ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 3 ≤ m x ∧ 3 ≤ m y

def TwoPath (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3)
    (U : Finset (Fin n)) (u v : Fin n) : Prop :=
  ∃ p₁ p₂ : G.Walk u v, p₁.IsPath ∧ InSet U p₁ ∧ p₂.IsPath ∧ InSet U p₂ ∧
    walkWeight w p₁ ≠ walkWeight w p₂

def ThreePath (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3)
    (U : Finset (Fin n)) (u v : Fin n) : Prop :=
  ∀ t : ZMod 3, ∃ p : G.Walk u v, p.IsPath ∧ InSet U p ∧ walkWeight w p = t

def ConfigC2 (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3)
    (U : Finset (Fin n)) (m : Fin n → ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 2 ≤ m x ∧ 2 ≤ m y ∧ TwoPath G w U x y

def ConfigC3 (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3)
    (U : Finset (Fin n)) (m : Fin n → ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 1 ≤ m x ∧ 1 ≤ m y ∧ ThreePath G w U x y

def Close4 (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3)
    (U : Finset (Fin n)) (m : Fin n → ℕ) : Prop :=
  ConfigA U m ∨ ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m

inductive CoreKind where
  | diamond
  | k4
  | k23p
  deriving DecidableEq

abbrev CoreKind.size : CoreKind → ℕ
  | .diamond => 4
  | .k4 => 4
  | .k23p => 5

def CoreKind.adj : CoreKind → Nat → Nat → Nat
  | .diamond => adjDiamond 1
  | .k4 => adjK4
  | .k23p => adjK23p

def CoreKind.deg : CoreKind → Nat → Nat
  | .diamond => degDiamond
  | .k4 => degK4
  | .k23p => degK23p

def CoreKind.rootIdx (ck : CoreKind) : Fin ck.size :=
  ⟨0, by cases ck <;> decide⟩

def IsCore (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3)
    (c : ZMod 3) (ck : CoreKind) (Vcore : Finset (Fin n)) (f : Fin ck.size → Fin n) : Prop :=
  c ≠ 0 ∧ Function.Injective f ∧ Vcore = Finset.univ.image f ∧
  ∀ i j : Fin ck.size,
    (G.Adj (f i) (f j) ↔ ck.adj i.val j.val ≠ 0) ∧
    (ck.adj i.val j.val ≠ 0 → w s(f i, f j) = if ck.adj i.val j.val = 1 then 0 else c)

def IsAdjInList {α : Type} (x y : α) : List α → Prop
  | a :: b :: rest => (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ IsAdjInList x y (b :: rest)
  | _ => False

def ConfigCorePendant (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3)
    (U : Finset (Fin n)) : Prop :=
  ∃ (c : ZMod 3) (ck : CoreKind) (Vcore : Finset (Fin n)) (f : Fin ck.size → Fin n)
    (tail : List (Fin n)),
    IsCore G w c ck Vcore f ∧
    tail.Nodup ∧
    (∀ z ∈ tail, z ∉ Vcore) ∧
    U = Vcore ∪ tail.toFinset ∧
    (∀ x ∈ U, ∀ y ∈ U, (x ∉ Vcore ∨ y ∉ Vcore) →
      (G.Adj x y ↔ IsAdjInList x y (f ck.rootIdx :: tail)))

def FiveState (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3)
    (U : Finset (Fin n)) (m : Fin n → ℕ) : Prop :=
  Close4 G w U m ∨ ConfigCorePendant G w U

-- Basic monotonicity and symmetry helpers
lemma twoPath_mono {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U V : Finset (Fin n)} {u v : Fin n} (hsub : U ⊆ V) (h : TwoPath G w U u v) :
    TwoPath G w V u v := by
  obtain ⟨p₁, p₂, hp1, hi1, hp2, hi2, hne⟩ := h
  exact ⟨p₁, p₂, hp1, inSet_mono hsub hi1, hp2, inSet_mono hsub hi2, hne⟩

lemma twoPath_symm {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {u v : Fin n} (h : TwoPath G w U u v) : TwoPath G w U v u := by
  obtain ⟨p₁, p₂, hp1, hi1, hp2, hi2, hne⟩ := h
  refine ⟨p₁.reverse, p₂.reverse, hp1.reverse, inSet_reverse hi1, hp2.reverse, inSet_reverse hi2, ?_⟩
  simpa [walkWeight_reverse] using hne

lemma threePath_mono {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U V : Finset (Fin n)} {u v : Fin n} (hsub : U ⊆ V) (h : ThreePath G w U u v) :
    ThreePath G w V u v := by
  intro t
  obtain ⟨p, hp, hi, hw⟩ := h t
  exact ⟨p, hp, inSet_mono hsub hi, hw⟩

lemma threePath_symm {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {u v : Fin n} (h : ThreePath G w U u v) : ThreePath G w U v u := by
  intro t
  obtain ⟨p, hp, hi, hw⟩ := h t
  exact ⟨p.reverse, hp.reverse, inSet_reverse hi, by simpa [walkWeight_reverse] using hw⟩

lemma threePath_to_twoPath {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {u v : Fin n} (h : ThreePath G w U u v) : TwoPath G w U u v := by
  obtain ⟨p0, hp0, hi0, hw0⟩ := h 0
  obtain ⟨p1, hp1, hi1, hw1⟩ := h 1
  exact ⟨p0, p1, hp0, hi0, hp1, hi1, by rw [hw0, hw1]; decide⟩

lemma twoPath_cons {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {v x y : Fin n} (hv : v ∈ U) (hvx : G.Adj v x)
    (htp : TwoPath G w (U.erase v) x y) : TwoPath G w U v y := by
  obtain ⟨p₁, p₂, hp1, hi1, hp2, hi2, hne⟩ := htp
  have hv1 : v ∉ p₁.support := fun h => (notMem_erase v U) (hi1 v h)
  have hv2 : v ∉ p₂.support := fun h => (notMem_erase v U) (hi2 v h)
  refine ⟨Walk.cons hvx p₁, Walk.cons hvx p₂, hp1.cons hv1,
    inSet_cons hv (inSet_mono (erase_subset _ _) hi1),
    hp2.cons hv2, inSet_cons hv (inSet_mono (erase_subset _ _) hi2), ?_⟩
  rw [walkWeight_cons, walkWeight_cons]
  exact zmod3_two_add_distinct hne

lemma threePath_cons {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {v x y : Fin n} (hv : v ∈ U) (hvx : G.Adj v x)
    (htp : ThreePath G w (U.erase v) x y) : ThreePath G w U v y := by
  intro t
  obtain ⟨p, hp, hi, hw⟩ := htp (t - w s(v, x))
  have hvn : v ∉ p.support := fun h => (notMem_erase v U) (hi v h)
  refine ⟨Walk.cons hvx p, hp.cons hvn, inSet_cons hv (inSet_mono (erase_subset _ _) hi), ?_⟩
  rw [walkWeight_cons, hw]
  ring

lemma twoPath_append_path {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U A B : Finset (Fin n)} {u r x : Fin n}
    (hA : A ⊆ U) (hB : B ⊆ U) (hinter : ∀ z, z ∈ A → z ∈ B → z = r)
    (p : G.Walk u r) (hp : p.IsPath) (hip : InSet A p)
    (htp : TwoPath G w B r x) : TwoPath G w U u x := by
  obtain ⟨q₁, q₂, hq1, hi1, hq2, hi2, hne⟩ := htp
  refine ⟨p.append q₁, p.append q₂,
    isPath_append_of_inter hp hq1 (fun z hz1 hz2 => hinter z (hip z hz1) (hi1 z hz2)),
    inSet_append (inSet_mono hA hip) (inSet_mono hB hi1),
    isPath_append_of_inter hp hq2 (fun z hz1 hz2 => hinter z (hip z hz1) (hi2 z hz2)),
    inSet_append (inSet_mono hA hip) (inSet_mono hB hi2), ?_⟩
  rw [walkWeight_append, walkWeight_append]
  exact zmod3_two_add_distinct hne

lemma close4_mono_m {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {m₁ m₂ : Fin n → ℕ} (hm : ∀ u ∈ U, m₁ u ≤ m₂ u)
    (h : Close4 G w U m₁) : Close4 G w U m₂ := by
  rcases h with ⟨x, hx, h4⟩ | ⟨x, hx, y, hy, hxy, h3x, h3y⟩ |
    ⟨x, hx, y, hy, hxy, h2x, h2y, htp⟩ | ⟨x, hx, y, hy, hxy, h1x, h1y, htp⟩
  · exact Or.inl ⟨x, hx, h4.trans (hm x hx)⟩
  · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, h3x.trans (hm x hx), h3y.trans (hm y hy)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, hx, y, hy, hxy, h2x.trans (hm x hx), h2y.trans (hm y hy), htp⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, hx, y, hy, hxy, h1x.trans (hm x hx), h1y.trans (hm y hy), htp⟩))

lemma close4_neg {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {m : Fin n → ℕ} (h : Close4 G (fun e => -w e) U m) : Close4 G w U m := by
  rcases h with hA | hB | ⟨x, hx, y, hy, hxy, h2x, h2y, p₁, p₂, hp1, hi1, hp2, hi2, hne⟩ |
    ⟨x, hx, y, hy, hxy, h1x, h1y, htp⟩
  · exact Or.inl hA
  · exact Or.inr (Or.inl hB)
  · refine Or.inr (Or.inr (Or.inl ⟨x, hx, y, hy, hxy, h2x, h2y, p₁, p₂, hp1, hi1, hp2, hi2, ?_⟩))
    intro heq
    apply hne
    rw [walkWeight_neg, walkWeight_neg, heq]
  · refine Or.inr (Or.inr (Or.inr ⟨x, hx, y, hy, hxy, h1x, h1y, ?_⟩))
    intro t
    obtain ⟨p, hp, hi, hw⟩ := htp (-t)
    rw [walkWeight_neg] at hw
    exact ⟨p, hp, hi, neg_inj.mp hw⟩

lemma twoPath_neg {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {u v : Fin n} (h : TwoPath G (fun e => -w e) U u v) : TwoPath G w U u v := by
  obtain ⟨p₁, p₂, hp1, hi1, hp2, hi2, hne⟩ := h
  refine ⟨p₁, p₂, hp1, hi1, hp2, hi2, fun heq => hne ?_⟩
  rw [walkWeight_neg, walkWeight_neg, heq]

lemma isCore_neg {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {ck : CoreKind} {Vcore : Finset (Fin n)} {f : Fin ck.size → Fin n}
    (h : IsCore G (fun e => -w e) c ck Vcore f) : IsCore G w (-c) ck Vcore f := by
  obtain ⟨hc, hinj, hV, hadj⟩ := h
  refine ⟨neg_ne_zero.mpr hc, hinj, hV, fun i j => ⟨(hadj i j).1, fun hne => ?_⟩⟩
  have hw := (hadj i j).2 hne
  split_ifs at hw ⊢
  · exact neg_eq_zero.mp hw
  · exact neg_inj.mp (by simpa using hw)

lemma fiveState_neg {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {m : Fin n → ℕ} (h : FiveState G (fun e => -w e) U m) :
    FiveState G w U m := by
  rcases h with h4 | ⟨c, ck, Vcore, f, tail, hcore, hnd, hdis, hU, hedg⟩
  · exact Or.inl (close4_neg h4)
  · exact Or.inr ⟨-c, ck, Vcore, f, tail, isCore_neg hcore, hnd, hdis, hU, hedg⟩

-- Unified witness soundness theorems
lemma sound_fastCheck_any {k : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {m : Fin n → ℕ} {f : Fin k → Fin n} {adj : Nat → Nat → Nat}
    {m_nat : Nat → Nat} {vIdx : Nat} {wit : Wit}
    (hno : NoZeroCycle G w)
    (R : EdgeRealizer G w U f adj)
    (hm : ∀ i : Fin k, m_nat i.val ≤ m (f i))
    (hv : vIdx < k)
    (hwf : witWF k vIdx wit = true)
    (hchk : fastCheck adj m_nat wit = true) :
    Close4 G w U m ∨ (witNoP2 wit = false ∧ ∃ x ∈ U, x ≠ f ⟨vIdx, hv⟩ ∧ 1 ≤ m x ∧ TwoPath G w U (f ⟨vIdx, hv⟩) x) := by
  cases wit with
  | Z vs =>
    exfalso
    have hwf0 : witWF k 0 (.Z vs) = true := hwf
    have hchk0 : fastCheck adj (fun _ => 0) (.Z vs) = true := hchk
    obtain ⟨u, c, hc, hw0⟩ := lift_cycleWF R hwf0 hchk0
    exact hno u c hc hw0
  | B x y =>
    simp only [witWF, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', nat_beq_false] at hwf
    simp only [fastCheck, Bool.and_eq_true, Nat.ble_eq] at hchk
    obtain ⟨⟨hx, hy⟩, hne⟩ := hwf
    left; right; left
    refine ⟨f ⟨x, hx⟩, R.mem _, f ⟨y, hy⟩, R.mem _, fun h => hne (congrArg Fin.val (R.inj h)),
      hchk.1.trans (hm ⟨x, hx⟩), hchk.2.trans (hm ⟨y, hy⟩)⟩
  | C2 x y p1 p2 =>
    simp only [witWF, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', nat_beq_false] at hwf
    obtain ⟨⟨⟨⟨hx, hy⟩, hne⟩, hwf1⟩, hwf2⟩ := hwf
    simp only [fastCheck, Bool.and_eq_true, Nat.ble_eq] at hchk
    obtain ⟨⟨hmx, hmy⟩, hmatch⟩ := hchk
    cases hs1 : edgesSum adj p1 0 with
    | none => rw [hs1] at hmatch; simp at hmatch
    | some w1 =>
      cases hs2 : edgesSum adj p2 0 with
      | none => rw [hs1, hs2] at hmatch; simp at hmatch
      | some w2 =>
        rw [hs1, hs2] at hmatch
        have hw12 : w1 ≠ w2 := by
          simpa [Bool.not_eq_true', nat_beq_false] using hmatch
        have hw1_lt : w1 < 3 := edgesSum_lt_three (by omega) hs1
        have hw2_lt : w2 < 3 := edgesSum_lt_three (by omega) hs2
        obtain ⟨q1, hq1, hi1, hwt1⟩ := lift_pathWF R hx hy hwf1 hs1
        obtain ⟨q2, hq2, hi2, hwt2⟩ := lift_pathWF R hx hy hwf2 hs2
        left; right; right; left
        refine ⟨f ⟨x, hx⟩, R.mem _, f ⟨y, hy⟩, R.mem _, fun h => hne (congrArg Fin.val (R.inj h)),
          hmx.trans (hm ⟨x, hx⟩), hmy.trans (hm ⟨y, hy⟩), q1, q2, hq1, hi1, hq2, hi2, ?_⟩
        rw [hwt1, hwt2]
        intro heq
        apply hw12
        have := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt hw1_lt, ZMod.val_natCast_of_lt hw2_lt] at this
        exact this
  | C3 x y p0 p1 p2 =>
    simp only [witWF, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', nat_beq_false] at hwf
    obtain ⟨⟨⟨⟨⟨hx, hy⟩, hne⟩, hwf0⟩, hwf1⟩, hwf2⟩ := hwf
    simp only [fastCheck, Bool.and_eq_true, Nat.ble_eq] at hchk
    obtain ⟨⟨hmx, hmy⟩, hmatch⟩ := hchk
    cases hs0 : edgesSum adj p0 0 with
    | none => rw [hs0] at hmatch; simp at hmatch
    | some w0 =>
      cases hs1 : edgesSum adj p1 0 with
      | none => rw [hs0, hs1] at hmatch; simp at hmatch
      | some w1 =>
        cases hs2 : edgesSum adj p2 0 with
        | none => rw [hs0, hs1, hs2] at hmatch; simp at hmatch
        | some w2 =>
          rw [hs0, hs1, hs2] at hmatch
          have hw0 : w0 = 0 ∧ w1 = 1 ∧ w2 = 2 := by
            rcases w0 with _ | _ <;> rcases w1 with _ | _ | _ <;> rcases w2 with _ | _ | _ | _ <;> simp at hmatch ⊢
          obtain ⟨rfl, rfl, rfl⟩ := hw0
          obtain ⟨q0, hq0, hi0, hwt0⟩ := lift_pathWF R hx hy hwf0 hs0
          obtain ⟨q1, hq1, hi1, hwt1⟩ := lift_pathWF R hx hy hwf1 hs1
          obtain ⟨q2, hq2, hi2, hwt2⟩ := lift_pathWF R hx hy hwf2 hs2
          left; right; right; right
          refine ⟨f ⟨x, hx⟩, R.mem _, f ⟨y, hy⟩, R.mem _, fun h => hne (congrArg Fin.val (R.inj h)),
            hmx.trans (hm ⟨x, hx⟩), hmy.trans (hm ⟨y, hy⟩), ?_⟩
          intro t
          rcases zmod3_cases t with rfl | rfl | rfl
          · exact ⟨q0, hq0, hi0, by simpa using hwt0⟩
          · exact ⟨q1, hq1, hi1, by simpa using hwt1⟩
          · exact ⟨q2, hq2, hi2, by simpa using hwt2⟩
  | P2 x p1 p2 =>
    simp only [witWF, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', nat_beq_false] at hwf
    obtain ⟨⟨⟨hx, hne⟩, hwf1⟩, hwf2⟩ := hwf
    simp only [fastCheck, Bool.and_eq_true, Nat.ble_eq] at hchk
    obtain ⟨hmx, hmatch⟩ := hchk
    cases hs1 : edgesSum adj p1 0 with
    | none => rw [hs1] at hmatch; simp at hmatch
    | some w1 =>
      cases hs2 : edgesSum adj p2 0 with
      | none => rw [hs1, hs2] at hmatch; simp at hmatch
      | some w2 =>
        rw [hs1, hs2] at hmatch
        have hw12 : w1 ≠ w2 := by
          simpa [Bool.not_eq_true', nat_beq_false] using hmatch
        have hw1_lt : w1 < 3 := edgesSum_lt_three (by omega) hs1
        have hw2_lt : w2 < 3 := edgesSum_lt_three (by omega) hs2
        obtain ⟨q1, hq1, hi1, hwt1⟩ := lift_pathWF R hv hx hwf1 hs1
        obtain ⟨q2, hq2, hi2, hwt2⟩ := lift_pathWF R hv hx hwf2 hs2
        right
        refine ⟨rfl, f ⟨x, hx⟩, R.mem _, fun h => hne (congrArg Fin.val (R.inj h)),
          hmx.trans (hm ⟨x, hx⟩), q1, q2, hq1, hi1, hq2, hi2, ?_⟩
        rw [hwt1, hwt2]
        intro heq
        apply hw12
        have := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt hw1_lt, ZMod.val_natCast_of_lt hw2_lt] at this
        exact this

lemma sound_fastCheck_cut {k : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {m : Fin n → ℕ} {f : Fin k → Fin n} {adj : Nat → Nat → Nat}
    {m_nat : Nat → Nat} {vIdx : Nat} {wit : Wit}
    (hno : NoZeroCycle G w) (R : EdgeRealizer G w U f adj)
    (hm : ∀ i : Fin k, m_nat i.val ≤ m (f i)) (hv : vIdx < k)
    (hwf : witWF k vIdx wit = true) (hchk : fastCheck adj m_nat wit = true) :
    Close4 G w U m ∨ ∃ x ∈ U, x ≠ f ⟨vIdx, hv⟩ ∧ 1 ≤ m x ∧ TwoPath G w U (f ⟨vIdx, hv⟩) x :=
  (sound_fastCheck_any hno R hm hv hwf hchk).imp_right And.right

lemma sound_fastCheck_close {k : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {m : Fin n → ℕ} {f : Fin k → Fin n} {adj : Nat → Nat → Nat}
    {m_nat : Nat → Nat} {vIdx : Nat} {wit : Wit}
    (hno : NoZeroCycle G w) (R : EdgeRealizer G w U f adj)
    (hm : ∀ i : Fin k, m_nat i.val ≤ m (f i)) (hv : vIdx < k)
    (hwf : witWFNoP2 k vIdx wit = true) (hchk : fastCheck adj m_nat wit = true) :
    Close4 G w U m := by
  simp only [witWFNoP2, Bool.and_eq_true] at hwf
  rcases sound_fastCheck_any hno R hm hv hwf.1 hchk with h | ⟨hfalse, _⟩
  · exact h
  · rw [hwf.2] at hfalse; cases hfalse

-- Lemma 3.3(i): Z/3Z 3-arc triad lemma (pure path dichotomy)
lemma triad_twoPath_dichotomy {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {a b d : Fin n}
    (hno : NoZeroCycle G w)
    (hbd : b ≠ d) (hda : d ≠ a)
    (pab : G.Walk a b) (pbd : G.Walk b d) (pda : G.Walk d a)
    (hpab : pab.IsPath) (hpbd : pbd.IsPath) (hpda : pda.IsPath)
    (hiab : InSet U pab) (hibd : InSet U pbd) (hida : InSet U pda)
    (hab_bd : ∀ z ∈ pab.support, z ∈ pbd.support → z = b)
    (hbd_da : ∀ z ∈ pbd.support, z ∈ pda.support → z = d)
    (hda_ab : ∀ z ∈ pda.support, z ∈ pab.support → z = a) :
    TwoPath G w U a b ∨ TwoPath G w U b d ∨ TwoPath G w U d a := by
  have h1_path : (pda.reverse.append pbd.reverse).IsPath :=
    isPath_append_of_inter hpda.reverse hpbd.reverse (fun z hz1 hz2 =>
      hbd_da z (by simpa [Walk.support_reverse] using hz2) (by simpa [Walk.support_reverse] using hz1))
  have h2_path : (pab.reverse.append pda.reverse).IsPath :=
    isPath_append_of_inter hpab.reverse hpda.reverse (fun z hz1 hz2 =>
      hda_ab z (by simpa [Walk.support_reverse] using hz2) (by simpa [Walk.support_reverse] using hz1))
  have h3_path : (pbd.reverse.append pab.reverse).IsPath :=
    isPath_append_of_inter hpbd.reverse hpab.reverse (fun z hz1 hz2 =>
      hab_bd z (by simpa [Walk.support_reverse] using hz2) (by simpa [Walk.support_reverse] using hz1))
  by_cases h1 : walkWeight w pab ≠ walkWeight w (pda.reverse.append pbd.reverse)
  · exact Or.inl ⟨pab, pda.reverse.append pbd.reverse, hpab, hiab, h1_path,
      inSet_append (inSet_reverse hida) (inSet_reverse hibd), h1⟩
  by_cases h2 : walkWeight w pbd ≠ walkWeight w (pab.reverse.append pda.reverse)
  · exact Or.inr (Or.inl ⟨pbd, pab.reverse.append pda.reverse, hpbd, hibd, h2_path,
      inSet_append (inSet_reverse hiab) (inSet_reverse hida), h2⟩)
  by_cases h3 : walkWeight w pda ≠ walkWeight w (pbd.reverse.append pab.reverse)
  · exact Or.inr (Or.inr ⟨pda, pbd.reverse.append pab.reverse, hpda, hida, h3_path,
      inSet_append (inSet_reverse hibd) (inSet_reverse hiab), h3⟩)
  exfalso
  push Not at h1 h2 h3
  rw [walkWeight_append, walkWeight_reverse, walkWeight_reverse] at h1 h2 h3
  have hS0 : walkWeight w pab + walkWeight w pbd + walkWeight w pda = 0 := by
    have hsum : walkWeight w pab + walkWeight w pbd + walkWeight w pda =
        (walkWeight w pda + walkWeight w pbd) + (walkWeight w pab + walkWeight w pda) +
        (walkWeight w pbd + walkWeight w pab) := by
      rw [← h1, ← h2, ← h3]
    linear_combination -hsum
  have hbd_da_path : (pbd.append pda).IsPath := isPath_append_of_inter hpbd hpda hbd_da
  have hlen : 2 ≤ (pbd.append pda).length := by
    have hlen1 : 1 ≤ pbd.length := by cases pbd with | nil => exact absurd rfl hbd | cons _ _ => simp
    have hlen2 : 1 ≤ pda.length := by cases pda with | nil => exact absurd rfl hda | cons _ _ => simp
    rw [Walk.length_append]; omega
  have hinter : ∀ z ∈ pab.support, z ∈ (pbd.append pda).support → z = a ∨ z = b := by
    intro z hz1 hz2
    rcases mem_support_append_iff'.mp hz2 with h | h
    · exact Or.inr (hab_bd z hz1 h)
    · exact Or.inl (hda_ab z h hz1)
  have hcyc := isCycle_of_two_paths hpab hbd_da_path hinter (Or.inr hlen)
  have hwt : walkWeight w (pab.append (pbd.append pda)) = 0 := by
    rw [walkWeight_append, walkWeight_append, ← add_assoc]
    exact hS0
  exact hno a (pab.append (pbd.append pda)) hcyc hwt

lemma triad_lemma {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {m : Fin n → ℕ} {a b d : Fin n}
    (hno : NoZeroCycle G w)
    (ha : a ∈ U) (hb : b ∈ U) (hd : d ∈ U)
    (hab : a ≠ b) (hbd : b ≠ d) (hda : d ≠ a)
    (hma : 2 ≤ m a) (hmb : 2 ≤ m b) (hmd : 2 ≤ m d)
    (pab : G.Walk a b) (pbd : G.Walk b d) (pda : G.Walk d a)
    (hpab : pab.IsPath) (hpbd : pbd.IsPath) (hpda : pda.IsPath)
    (hiab : InSet U pab) (hibd : InSet U pbd) (hida : InSet U pda)
    (hab_bd : ∀ z ∈ pab.support, z ∈ pbd.support → z = b)
    (hbd_da : ∀ z ∈ pbd.support, z ∈ pda.support → z = d)
    (hda_ab : ∀ z ∈ pda.support, z ∈ pab.support → z = a) :
    ConfigC2 G w U m := by
  rcases triad_twoPath_dichotomy hno hbd hda pab pbd pda hpab hpbd hpda hiab hibd hida hab_bd hbd_da hda_ab
    with h | h | h
  · exact ⟨a, ha, b, hb, hab, hma, hmb, h⟩
  · exact ⟨b, hb, d, hd, hbd, hmb, hmd, h⟩
  · exact ⟨d, hd, a, ha, hda, hmd, hma, h⟩

-- Lemma 3.3(ii): Cauchy-Davenport cut-vertex gluing
lemma cut_glue_C3 {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U C₁ C₂ : Finset (Fin n)} {m : Fin n → ℕ} {v x₁ x₂ : Fin n}
    (hv : v ∈ U) (h1 : C₁ ⊆ U.erase v) (h2 : C₂ ⊆ U.erase v) (hdis : Disjoint C₁ C₂)
    (hx1 : x₁ ∈ C₁) (hx2 : x₂ ∈ C₂) (hm1 : 1 ≤ m x₁) (hm2 : 1 ≤ m x₂)
    (htp1 : TwoPath G w (insert v C₁) v x₁) (htp2 : TwoPath G w (insert v C₂) v x₂) :
    ConfigC3 G w U m := by
  obtain ⟨p₁, p₂, hp1, hi1, hp2, hi2, hnep⟩ := htp1
  obtain ⟨q₁, q₂, hq1, hj1, hq2, hj2, hneq⟩ := htp2
  have hxne : x₁ ≠ x₂ := fun h => Finset.disjoint_left.mp hdis hx1 (h ▸ hx2)
  have hsub1 : insert v C₁ ⊆ U := insert_subset hv (h1.trans (erase_subset _ _))
  have hsub2 : insert v C₂ ⊆ U := insert_subset hv (h2.trans (erase_subset _ _))
  have glue : ∀ (p : G.Walk v x₁) (q : G.Walk v x₂),
      p.IsPath → InSet (insert v C₁) p → q.IsPath → InSet (insert v C₂) q →
      (p.reverse.append q).IsPath ∧ InSet U (p.reverse.append q) ∧
        walkWeight w (p.reverse.append q) = walkWeight w p + walkWeight w q := by
    intro p q hp hip hq hiq
    refine ⟨isPath_append_of_inter hp.reverse hq (fun z hz1 hz2 => ?_),
      inSet_append (inSet_mono hsub1 (inSet_reverse hip)) (inSet_mono hsub2 hiq),
      by rw [walkWeight_append, walkWeight_reverse]⟩
    have h1z := mem_insert.mp (hip z (by simpa [Walk.support_reverse] using hz1))
    have h2z := mem_insert.mp (hiq z hz2)
    rcases h1z with rfl | h1c
    · rfl
    · rcases h2z with rfl | h2c
      · rfl
      · exact (Finset.disjoint_left.mp hdis h1c h2c).elim
  refine ⟨x₁, mem_of_mem_erase (h1 hx1), x₂, mem_of_mem_erase (h2 hx2), hxne, hm1, hm2, ?_⟩
  intro t
  rcases cauchy_davenport_zmod3 hnep hneq t with ht | ht | ht | ht
  · obtain ⟨hp, hi, hw⟩ := glue p₁ q₁ hp1 hi1 hq1 hj1; exact ⟨_, hp, hi, by rw [hw, ht]⟩
  · obtain ⟨hp, hi, hw⟩ := glue p₁ q₂ hp1 hi1 hq2 hj2; exact ⟨_, hp, hi, by rw [hw, ht]⟩
  · obtain ⟨hp, hi, hw⟩ := glue p₂ q₁ hp2 hi2 hq1 hj1; exact ⟨_, hp, hi, by rw [hw, ht]⟩
  · obtain ⟨hp, hi, hw⟩ := glue p₂ q₂ hp2 hi2 hq2 hj2; exact ⟨_, hp, hi, by rw [hw, ht]⟩

-- General disjoint-set edge gluing: (u ~> a in A, 2 weights) + edge (a,b) + (b ~> z in B, 2 weights) -> C3!
lemma glue_disjoint_edge_C3 {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U A B : Finset (Fin n)} {m : Fin n → ℕ} {u a b z : Fin n}
    (hA : A ⊆ U) (hB : B ⊆ U) (hdis : Disjoint A B)
    (hu : u ∈ A) (ha : a ∈ A) (_hb : b ∈ B) (hz : z ∈ B)
    (hmu : 1 ≤ m u) (hmz : 1 ≤ m z) (hab : G.Adj a b)
    (htpA : TwoPath G w A u a) (htpB : TwoPath G w B b z) :
    ConfigC3 G w U m := by
  obtain ⟨p₁, p₂, hp1, hi1, hp2, hi2, hnep⟩ := htpA
  obtain ⟨q₁, q₂, hq1, hj1, hq2, hj2, hneq⟩ := htpB
  have huz : u ≠ z := fun h => Finset.disjoint_left.mp hdis hu (h ▸ hz)
  have hnep' : walkWeight w p₁ + w s(a, b) ≠ walkWeight w p₂ + w s(a, b) :=
    fun h => hnep (add_right_cancel h)
  have glue : ∀ (p : G.Walk u a) (q : G.Walk b z),
      p.IsPath → InSet A p → q.IsPath → InSet B q →
      (p.append (Walk.cons hab q)).IsPath ∧ InSet U (p.append (Walk.cons hab q)) ∧
        walkWeight w (p.append (Walk.cons hab q)) = (walkWeight w p + w s(a, b)) + walkWeight w q := by
    intro p q hp hip hq hiq
    have ha_not_q : a ∉ q.support := fun h => Finset.disjoint_left.mp hdis ha (hiq a h)
    have hcq : (Walk.cons hab q).IsPath := hq.cons ha_not_q
    refine ⟨isPath_append_of_inter hp hcq (fun x hx1 hx2 => ?_),
      inSet_append (inSet_mono hA hip) (inSet_cons (hA ha) (inSet_mono hB hiq)),
      by rw [walkWeight_append, walkWeight_cons, add_assoc]⟩
    rw [Walk.support_cons, List.mem_cons] at hx2
    rcases hx2 with rfl | hx2
    · rfl
    · exact (Finset.disjoint_left.mp hdis (hip x hx1) (hiq x hx2)).elim
  refine ⟨u, hA hu, z, hB hz, huz, hmu, hmz, ?_⟩
  intro t
  rcases cauchy_davenport_zmod3 hnep' hneq t with ht | ht | ht | ht
  · obtain ⟨hp, hi, hw⟩ := glue p₁ q₁ hp1 hi1 hq1 hj1; exact ⟨_, hp, hi, by rw [hw, ht]⟩
  · obtain ⟨hp, hi, hw⟩ := glue p₁ q₂ hp1 hi1 hq2 hj2; exact ⟨_, hp, hi, by rw [hw, ht]⟩
  · obtain ⟨hp, hi, hw⟩ := glue p₂ q₁ hp2 hi2 hq1 hj1; exact ⟨_, hp, hi, by rw [hw, ht]⟩
  · obtain ⟨hp, hi, hw⟩ := glue p₂ q₂ hp2 hi2 hq2 hj2; exact ⟨_, hp, hi, by rw [hw, ht]⟩

-- StalledC2 structure
def StalledC2 (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3)
    (C : Finset (Fin n)) (v : Fin n) (m : Fin n → ℕ) : Prop :=
  ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧ m x = 1 ∧ m y = 1 ∧
    ∃ c : ZMod 3, c ≠ 0 ∧ w s(v, x) = c ∧ w s(v, y) = c ∧
      (∃ p0 : G.Walk x y, p0.IsPath ∧ InSet C p0 ∧ walkWeight w p0 = 0) ∧
      (∃ p2 : G.Walk x y, p2.IsPath ∧ InSet C p2 ∧ walkWeight w p2 = 2 * c)

-- Cut-component lift lemmas for B, C2, C3 (arbitrary cut-vertex v, assuming min-deg >= 2 on U)
lemma lift_configB_cut {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U C : Finset (Fin n)} {v : Fin n}
    (hno : NoZeroCycle G w) (hv : v ∈ U) (hsub : C ⊆ U.erase v)
    (hno_out : ∀ a ∈ C, ∀ b ∈ U.erase v, b ∉ C → ¬ G.Adj a b)
    (hconn : IsConnSet G C) (hmin2 : ∀ u ∈ U, 2 ≤ degU G U u)
    (hB : ConfigB C (defM G C)) :
    Close4 G w U (defM G U) ∨ ∃ x ∈ C, 1 ≤ defM G U x ∧ TwoPath G w (insert v C) v x := by
  obtain ⟨x, hx, y, hy, hxy, hmx, hmy⟩ := hB
  have hdx := degU_comp_add hv hsub hno_out hx
  have hdy := degU_comp_add hv hsub hno_out hy
  have h2x := hmin2 x (mem_of_mem_erase (hsub hx))
  have h2y := hmin2 y (mem_of_mem_erase (hsub hy))
  unfold defM at hmx hmy
  have hvx : G.Adj v x := by by_contra h; rw [if_neg h, add_zero] at hdx; omega
  have hvy : G.Adj v y := by by_contra h; rw [if_neg h, add_zero] at hdy; omega
  have hmux : 2 ≤ defM G U x := by unfold defM; rw [if_pos hvx] at hdx; omega
  have hmuy : 2 ≤ defM G U y := by unfold defM; rw [if_pos hvy] at hdy; omega
  obtain ⟨p, hp, hip⟩ := hconn.2 x hx y hy
  have hsubI : insert v C ⊆ U := insert_subset hv (hsub.trans (erase_subset _ _))
  have hv_not : v ∉ p.support := fun h => (notMem_erase v U) (hsub (hip v h))
  have hvx_p : (Walk.cons hvx .nil : G.Walk v x).IsPath := by simp [hvx.ne]
  have hyv_p : (Walk.cons hvy.symm .nil : G.Walk y v).IsPath := by simp [hvy.ne.symm]
  have hi_vx : InSet (insert v C) (Walk.cons hvx .nil) :=
    inSet_cons (mem_insert_self v C) (inSet_nil (mem_insert_of_mem hx))
  have hi_yv : InSet (insert v C) (Walk.cons hvy.symm .nil) :=
    inSet_cons (mem_insert_of_mem hy) (inSet_nil (mem_insert_self v C))
  have hi_p : InSet (insert v C) p := inSet_mono (subset_insert v C) hip
  have h12 : ∀ z ∈ (Walk.cons hvx .nil).support, z ∈ p.support → z = x := by
    intro z hz1 hz2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz1
    rcases hz1 with rfl | rfl
    · exact (hv_not hz2).elim
    · rfl
  have h23 : ∀ z ∈ p.support, z ∈ (Walk.cons hvy.symm .nil).support → z = y := by
    intro z hz1 hz2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
    rcases hz2 with rfl | rfl
    · rfl
    · exact (hv_not hz1).elim
  have h31 : ∀ z ∈ (Walk.cons hvy.symm .nil).support, z ∈ (Walk.cons hvx .nil).support → z = v := by
    intro z hz1 hz2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · exact (hvy.ne h.symm).elim
    · exact (hxy h.symm).elim
    · rfl
    · exact (hvx.ne h).elim
  rcases triad_twoPath_dichotomy hno hxy hvy.ne.symm
      (Walk.cons hvx .nil) p (Walk.cons hvy.symm .nil) hvx_p hp hyv_p hi_vx hi_p hi_yv h12 h23 h31
    with htp | htp | htp
  · exact Or.inr ⟨x, hx, by omega, htp⟩
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨x, mem_of_mem_erase (hsub hx), y, mem_of_mem_erase (hsub hy),
      hxy, hmux, hmuy, twoPath_mono hsubI htp⟩)))
  · exact Or.inr ⟨y, hy, by omega, twoPath_symm htp⟩

lemma lift_configC2_cut {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U C : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ U) (hsub : C ⊆ U.erase v)
    (hno_out : ∀ a ∈ C, ∀ b ∈ U.erase v, b ∉ C → ¬ G.Adj a b)
    (hC2 : ConfigC2 G w C (defM G C)) :
    Close4 G w U (defM G U) ∨ ∃ x ∈ C, 1 ≤ defM G U x ∧ TwoPath G w (insert v C) v x := by
  obtain ⟨x, hx, y, hy, hxy, hmx, hmy, htp⟩ := hC2
  have hdx := degU_comp_add hv hsub hno_out hx
  have hdy := degU_comp_add hv hsub hno_out hy
  have hmux_ge : 1 ≤ defM G U x := by
    unfold defM at hmx ⊢; split_ifs at hdx <;> omega
  have hmuy_ge : 1 ≤ defM G U y := by
    unfold defM at hmy ⊢; split_ifs at hdy <;> omega
  by_cases hvx : G.Adj v x
  · right
    refine ⟨y, hy, hmuy_ge, twoPath_cons (mem_insert_self v C) hvx ?_⟩
    refine twoPath_mono ?_ htp
    intro z hz
    exact mem_erase.mpr ⟨fun hzv => (notMem_erase v U) (hsub (hzv ▸ hz)), mem_insert_of_mem hz⟩
  · by_cases hvy : G.Adj v y
    · right
      refine ⟨x, hx, hmux_ge, twoPath_cons (mem_insert_self v C) hvy ?_⟩
      refine twoPath_mono ?_ (twoPath_symm htp)
      intro z hz
      exact mem_erase.mpr ⟨fun hzv => (notMem_erase v U) (hsub (hzv ▸ hz)), mem_insert_of_mem hz⟩
    · left; right; right; left
      have hmux2 : 2 ≤ defM G U x := by unfold defM at hmx ⊢; rw [if_neg hvx, add_zero] at hdx; omega
      have hmuy2 : 2 ≤ defM G U y := by unfold defM at hmy ⊢; rw [if_neg hvy, add_zero] at hdy; omega
      exact ⟨x, mem_of_mem_erase (hsub hx), y, mem_of_mem_erase (hsub hy), hxy, hmux2, hmuy2,
        twoPath_mono (hsub.trans (erase_subset _ _)) htp⟩

lemma lift_configC3_cut {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U C : Finset (Fin n)} {v : Fin n}
    (hno : NoZeroCycle G w) (hv : v ∈ U) (hsub : C ⊆ U.erase v)
    (hno_out : ∀ a ∈ C, ∀ b ∈ U.erase v, b ∉ C → ¬ G.Adj a b)
    (hC3 : ConfigC3 G w C (defM G C)) :
    Close4 G w U (defM G U) ∨ ∃ x ∈ C, 1 ≤ defM G U x ∧ TwoPath G w (insert v C) v x := by
  obtain ⟨x, hx, y, hy, hxy, hmx, hmy, htp⟩ := hC3
  have hdx := degU_comp_add hv hsub hno_out hx
  have hdy := degU_comp_add hv hsub hno_out hy
  by_cases hvx : G.Adj v x
  · by_cases hvy : G.Adj v y
    · exfalso
      obtain ⟨p, hp, hip, hwt⟩ := htp (-(w s(v, x) + w s(y, v)))
      have hv_not : v ∉ p.support := fun h => (notMem_erase v U) (hsub (hip v h))
      have hcyc := isCycle_cons_append_edge hxy hvx hvy.symm hp hv_not
      have hw0 : walkWeight w (Walk.cons hvx (p.append (Walk.cons hvy.symm .nil))) = 0 := by
        rw [walkWeight_cons_append_edge, hwt]; ring
      exact hno v _ hcyc hw0
    · right
      have hmuy : 1 ≤ defM G U y := by unfold defM at hmy ⊢; rw [if_neg hvy, add_zero] at hdy; omega
      refine ⟨y, hy, hmuy, twoPath_cons (mem_insert_self v C) hvx ?_⟩
      refine twoPath_mono ?_ (threePath_to_twoPath htp)
      intro z hz
      exact mem_erase.mpr ⟨fun hzv => (notMem_erase v U) (hsub (hzv ▸ hz)), mem_insert_of_mem hz⟩
  · by_cases hvy : G.Adj v y
    · right
      have hmux : 1 ≤ defM G U x := by unfold defM at hmx ⊢; rw [if_neg hvx, add_zero] at hdx; omega
      refine ⟨x, hx, hmux, twoPath_cons (mem_insert_self v C) hvy ?_⟩
      refine twoPath_mono ?_ (threePath_to_twoPath (threePath_symm htp))
      intro z hz
      exact mem_erase.mpr ⟨fun hzv => (notMem_erase v U) (hsub (hzv ▸ hz)), mem_insert_of_mem hz⟩
    · left; right; right; right
      have hmux : 1 ≤ defM G U x := by unfold defM at hmx ⊢; rw [if_neg hvx, add_zero] at hdx; omega
      have hmuy : 1 ≤ defM G U y := by unfold defM at hmy ⊢; rw [if_neg hvy, add_zero] at hdy; omega
      exact ⟨x, mem_of_mem_erase (hsub hx), y, mem_of_mem_erase (hsub hy), hxy, hmux, hmuy,
        threePath_mono (hsub.trans (erase_subset _ _)) htp⟩

-- Single-component (v maximizer) lift lemmas for C3 and C2
lemma lift_configC3_max {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {v : Fin n}
    (hno : NoZeroCycle G w) (hv : v ∈ U)
    (hmax : ∀ u ∈ U, defM G U u ≤ defM G U v)
    (hC3 : ConfigC3 G w (U.erase v) (defM G (U.erase v))) :
    ConfigC3 G w U (defM G U) := by
  obtain ⟨x, hx, y, hy, hxy, hmx, hmy, htp⟩ := hC3
  have hdx := degU_erase_eq (G := G) hv hx
  have hdy := degU_erase_eq (G := G) hv hy
  by_cases hvx : G.Adj v x
  · by_cases hvy : G.Adj v y
    · exfalso
      obtain ⟨p, hp, hip, hwt⟩ := htp (-(w s(v, x) + w s(y, v)))
      have hv_not : v ∉ p.support := fun h => (notMem_erase v U) (hip v h)
      have hcyc := isCycle_cons_append_edge hxy hvx hvy.symm hp hv_not
      have hw0 : walkWeight w (Walk.cons hvx (p.append (Walk.cons hvy.symm .nil))) = 0 := by
        rw [walkWeight_cons_append_edge, hwt]; ring
      exact hno v _ hcyc hw0
    · have hmuy : 1 ≤ defM G U y := by unfold defM at hmy ⊢; rw [if_neg hvy, add_zero] at hdy; omega
      have hmuv : 1 ≤ defM G U v := hmuy.trans (hmax y (mem_of_mem_erase hy))
      exact ⟨v, hv, y, mem_of_mem_erase hy, (ne_of_mem_erase hy).symm, hmuv, hmuy,
        threePath_cons hv hvx htp⟩
  · by_cases hvy : G.Adj v y
    · have hmux : 1 ≤ defM G U x := by unfold defM at hmx ⊢; rw [if_neg hvx, add_zero] at hdx; omega
      have hmuv : 1 ≤ defM G U v := hmux.trans (hmax x (mem_of_mem_erase hx))
      exact ⟨v, hv, x, mem_of_mem_erase hx, (ne_of_mem_erase hx).symm, hmuv, hmux,
        threePath_cons hv hvy (threePath_symm htp)⟩
    · have hmux : 1 ≤ defM G U x := by unfold defM at hmx ⊢; rw [if_neg hvx, add_zero] at hdx; omega
      have hmuy : 1 ≤ defM G U y := by unfold defM at hmy ⊢; rw [if_neg hvy, add_zero] at hdy; omega
      exact ⟨x, mem_of_mem_erase hx, y, mem_of_mem_erase hy, hxy, hmux, hmuy,
        threePath_mono (erase_subset _ _) htp⟩

private lemma zmod3_c2_stall_dichotomy (a b u r : ZMod 3)
    (hur : u ≠ r) (h1 : a + b + u ≠ 0) (h2 : a + b + r ≠ 0) :
    (a + b ≠ u ∧ a + b ≠ r) ∨
    (a ≠ b + u ∧ a ≠ b + r) ∨
    (b ≠ a + u ∧ b ≠ a + r) ∨
    (a ≠ 0 ∧ a = b ∧ ((u = 0 ∧ r = 2 * a) ∨ (r = 0 ∧ u = 2 * a))) := by
  revert a b u r hur h1 h2
  decide

lemma lift_configC2_max {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {v : Fin n}
    (hno : NoZeroCycle G w) (hv : v ∈ U)
    (hmax : ∀ u ∈ U, defM G U u ≤ defM G U v)
    (hC2 : ConfigC2 G w (U.erase v) (defM G (U.erase v))) :
    Close4 G w U (defM G U) ∨ StalledC2 G w (U.erase v) v (defM G U) := by
  obtain ⟨x, hx, y, hy, hxy, hmx, hmy, htp⟩ := hC2
  have hdx := degU_erase_eq (G := G) hv hx
  have hdy := degU_erase_eq (G := G) hv hy
  have hmux_ge : 1 ≤ defM G U x := by unfold defM at hmx ⊢; split_ifs at hdx <;> omega
  have hmuy_ge : 1 ≤ defM G U y := by unfold defM at hmy ⊢; split_ifs at hdy <;> omega
  by_cases h2x : 2 ≤ defM G U x
  · by_cases h2y : 2 ≤ defM G U y
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨x, mem_of_mem_erase hx, y, mem_of_mem_erase hy, hxy,
        h2x, h2y, twoPath_mono (erase_subset _ _) htp⟩)))
    · have hvy : G.Adj v y := by by_contra h; unfold defM at hmy h2y; rw [if_neg h, add_zero] at hdy; omega
      have h2v : 2 ≤ defM G U v := h2x.trans (hmax x (mem_of_mem_erase hx))
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨v, hv, x, mem_of_mem_erase hx, (ne_of_mem_erase hx).symm,
        h2v, h2x, twoPath_cons hv hvy (twoPath_symm htp)⟩)))
  · have hvx : G.Adj v x := by by_contra h; unfold defM at hmx h2x; rw [if_neg h, add_zero] at hdx; omega
    by_cases h2y : 2 ≤ defM G U y
    · have h2v : 2 ≤ defM G U v := h2y.trans (hmax y (mem_of_mem_erase hy))
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨v, hv, y, mem_of_mem_erase hy, (ne_of_mem_erase hy).symm,
        h2v, h2y, twoPath_cons hv hvx htp⟩)))
    · have hvy : G.Adj v y := by by_contra h; unfold defM at hmy h2y; rw [if_neg h, add_zero] at hdy; omega
      have hmux1 : defM G U x = 1 := by omega
      have hmuy1 : defM G U y = 1 := by omega
      have hmuv1 : 1 ≤ defM G U v := hmux_ge.trans (hmax x (mem_of_mem_erase hx))
      obtain ⟨p₁, p₂, hp1, hi1, hp2, hi2, hnep⟩ := htp
      have hv_not1 : v ∉ p₁.support := fun h => (notMem_erase v U) (hi1 v h)
      have hv_not2 : v ∉ p₂.support := fun h => (notMem_erase v U) (hi2 v h)
      have hcyc1 : w s(v, x) + w s(v, y) + walkWeight w p₁ ≠ 0 := by
        intro h0
        have hc := isCycle_cons_append_edge hxy hvx hvy.symm hp1 hv_not1
        apply hno v _ hc
        rw [walkWeight_cons_append_edge, Sym2.eq_swap (a := y) (b := v)]
        linear_combination h0
      have hcyc2 : w s(v, x) + w s(v, y) + walkWeight w p₂ ≠ 0 := by
        intro h0
        have hc := isCycle_cons_append_edge hxy hvx hvy.symm hp2 hv_not2
        apply hno v _ hc
        rw [walkWeight_cons_append_edge, Sym2.eq_swap (a := y) (b := v)]
        linear_combination h0
      rcases zmod3_c2_stall_dichotomy (w s(v, x)) (w s(v, y)) (walkWeight w p₁) (walkWeight w p₂)
          hnep hcyc1 hcyc2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hc0, hab, hor⟩
      · -- ThreePath x y using p1, p2, x-v-y
        left; right; right; right
        refine ⟨x, mem_of_mem_erase hx, y, mem_of_mem_erase hy, hxy, hmux_ge, hmuy_ge, ?_⟩
        intro t
        have hthree : ∀ z : ZMod 3, z = walkWeight w p₁ ∨ z = walkWeight w p₂ ∨ z = w s(v, x) + w s(v, y) := by
          obtain ⟨c3, hc31, hc32, hall⟩ := zmod3_three_vals hnep
          have hce : w s(v, x) + w s(v, y) = c3 := by
            rcases hall (w s(v, x) + w s(v, y)) with h | h | h
            · exact (h1 h).elim
            · exact (h2 h).elim
            · exact h
          rw [hce]; exact hall
        rcases hthree t with rfl | rfl | rfl
        · exact ⟨p₁, hp1, inSet_mono (erase_subset _ _) hi1, rfl⟩
        · exact ⟨p₂, hp2, inSet_mono (erase_subset _ _) hi2, rfl⟩
        · refine ⟨Walk.cons hvx.symm (Walk.cons hvy .nil), ?_,
            inSet_cons (mem_of_mem_erase hx) (inSet_cons hv (inSet_nil (mem_of_mem_erase hy))), ?_⟩
          · rw [Walk.isPath_def]; simp [hvx.ne.symm, hxy, hvy.ne]
          · simp [walkWeight_cons, walkWeight_nil, Sym2.eq_swap]
      · -- ThreePath v x using v-x, v-y~p1.rev~x, v-y~p2.rev~x
        left; right; right; right
        refine ⟨v, hv, x, mem_of_mem_erase hx, (ne_of_mem_erase hx).symm, hmuv1, hmux_ge, ?_⟩
        intro t
        have hne' : w s(v, y) + walkWeight w p₁ ≠ w s(v, y) + walkWeight w p₂ :=
          zmod3_two_add_distinct hnep
        obtain ⟨c3, hc31, hc32, hall⟩ := zmod3_three_vals hne'
        have hce : w s(v, x) = c3 := by
          rcases hall (w s(v, x)) with h | h | h
          · exact (h1 h).elim
          · exact (h2 h).elim
          · exact h
        rcases hall t with rfl | rfl | rfl
        · refine ⟨Walk.cons hvy p₁.reverse, hp1.reverse.cons (by simpa [Walk.support_reverse] using hv_not1),
            inSet_cons hv (inSet_mono (erase_subset _ _) (inSet_reverse hi1)), by simp [walkWeight_cons, walkWeight_reverse]⟩
        · refine ⟨Walk.cons hvy p₂.reverse, hp2.reverse.cons (by simpa [Walk.support_reverse] using hv_not2),
            inSet_cons hv (inSet_mono (erase_subset _ _) (inSet_reverse hi2)), by simp [walkWeight_cons, walkWeight_reverse]⟩
        · refine ⟨Walk.cons hvx .nil, by simp [hvx.ne], inSet_cons hv (inSet_nil (mem_of_mem_erase hx)), ?_⟩
          simp [walkWeight_cons, walkWeight_nil, hce]
      · -- ThreePath v y using v-y, v-x~p1~y, v-x~p2~y
        left; right; right; right
        refine ⟨v, hv, y, mem_of_mem_erase hy, (ne_of_mem_erase hy).symm, hmuv1, hmuy_ge, ?_⟩
        intro t
        have hne' : w s(v, x) + walkWeight w p₁ ≠ w s(v, x) + walkWeight w p₂ :=
          zmod3_two_add_distinct hnep
        obtain ⟨c3, hc31, hc32, hall⟩ := zmod3_three_vals hne'
        have hce : w s(v, y) = c3 := by
          rcases hall (w s(v, y)) with h | h | h
          · exact (h1 h).elim
          · exact (h2 h).elim
          · exact h
        rcases hall t with rfl | rfl | rfl
        · refine ⟨Walk.cons hvx p₁, hp1.cons hv_not1,
            inSet_cons hv (inSet_mono (erase_subset _ _) hi1), by simp [walkWeight_cons]⟩
        · refine ⟨Walk.cons hvx p₂, hp2.cons hv_not2,
            inSet_cons hv (inSet_mono (erase_subset _ _) hi2), by simp [walkWeight_cons]⟩
        · refine ⟨Walk.cons hvy .nil, by simp [hvy.ne], inSet_cons hv (inSet_nil (mem_of_mem_erase hy)), ?_⟩
          simp [walkWeight_cons, walkWeight_nil, hce]
      · -- StalledC2!
        right
        refine ⟨x, hx, y, hy, hxy, hvx, hvy, hmux1, hmuy1, w s(v, x), hc0, rfl, hab.symm, ?_⟩
        rcases hor with ⟨hp10, hp22⟩ | ⟨hp20, hp12⟩
        · exact ⟨⟨p₁, hp1, hi1, hp10⟩, ⟨p₂, hp2, hi2, hp22⟩⟩
        · exact ⟨⟨p₂, hp2, hi2, hp20⟩, ⟨p₁, hp1, hi1, hp12⟩⟩

-- Core structural lemmas
lemma isCore_mem {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {ck : CoreKind} {Vcore : Finset (Fin n)} {f : Fin ck.size → Fin n}
    (hcore : IsCore G w c ck Vcore f) (i : Fin ck.size) : f i ∈ Vcore := by
  rw [hcore.2.2.1]
  exact mem_image_of_mem f (mem_univ i)

lemma isCore_card {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {ck : CoreKind} {Vcore : Finset (Fin n)} {f : Fin ck.size → Fin n}
    (hcore : IsCore G w c ck Vcore f) : Vcore.card = ck.size := by
  rw [hcore.2.2.1, card_image_of_injective _ hcore.2.1, card_fin]

private lemma core_adj_deg_count (ck : CoreKind) (i : Fin ck.size) :
    (Finset.univ.filter (fun j : Fin ck.size => ck.adj i.val j.val ≠ 0)).card = ck.deg i.val := by
  cases ck <;> fin_cases i <;> decide

lemma isCore_degU {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {ck : CoreKind} {Vcore : Finset (Fin n)} {f : Fin ck.size → Fin n}
    (hcore : IsCore G w c ck Vcore f) (i : Fin ck.size) :
    degU G Vcore (f i) = ck.deg i.val := by
  unfold degU
  rw [hcore.2.2.1, filter_image, card_image_of_injective _ hcore.2.1]
  have heq : (Finset.univ.filter (fun j : Fin ck.size => G.Adj (f i) (f j))) =
      (Finset.univ.filter (fun j : Fin ck.size => ck.adj i.val j.val ≠ 0)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    exact (hcore.2.2.2 i j).1
  rw [heq]
  exact core_adj_deg_count ck i

def isCore_realizer_one {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {ck : CoreKind} {Vcore : Finset (Fin n)} {f : Fin ck.size → Fin n}
    (hcore : IsCore G w 1 ck Vcore f) :
    EdgeRealizer G w Vcore f ck.adj :=
  EdgeRealizer.ofDirect (by cases ck <;> decide) hcore.2.1 (isCore_mem hcore) (fun a b hne => by
    refine ⟨(hcore.2.2.2 a b).1.mpr hne, ?_⟩
    have hw := (hcore.2.2.2 a b).2 hne
    have hval : ck.adj a.val b.val = 1 ∨ ck.adj a.val b.val = 2 := by
      clear hw
      cases ck <;> fin_cases a <;> fin_cases b <;> revert hne <;> decide
    rcases hval with h1 | h2
    · rw [if_pos h1] at hw; rw [h1]; exact hw
    · rw [if_neg (by omega)] at hw; rw [h2]; exact hw)

-- Remark 3.2: TwoPath between any non-(0,1)-in-diamond pair of vertices in a core!
private def corePairPaths : CoreKind → Nat → Nat → List Nat × List Nat
  | .diamond, 0, 2 => ([0, 2], [0, 3, 1, 2])
  | .diamond, 0, 3 => ([0, 3], [0, 2, 1, 3])
  | .diamond, 1, 2 => ([1, 2], [1, 3, 0, 2])
  | .diamond, 1, 3 => ([1, 3], [1, 2, 0, 3])
  | .diamond, 2, 3 => ([2, 3], [2, 0, 3])
  | .k4, 0, 1 => ([0, 1], [0, 3, 2, 1])
  | .k4, 0, 2 => ([0, 2], [0, 1, 2])
  | .k4, 0, 3 => ([0, 3], [0, 1, 2, 3])
  | .k4, 1, 2 => ([1, 2], [1, 0, 3, 2])
  | .k4, 1, 3 => ([1, 3], [1, 0, 3])
  | .k4, 2, 3 => ([2, 3], [2, 1, 0, 3])
  | .k23p, 0, 1 => ([0, 1], [0, 2, 3, 1])
  | .k23p, 0, 2 => ([0, 2], [0, 1, 3, 2])
  | .k23p, 0, 3 => ([0, 1, 3], [0, 1, 4, 2, 3])
  | .k23p, 0, 4 => ([0, 1, 4], [0, 1, 3, 2, 4])
  | .k23p, 1, 2 => ([1, 0, 2], [1, 3, 2])
  | .k23p, 1, 3 => ([1, 3], [1, 4, 2, 3])
  | .k23p, 1, 4 => ([1, 4], [1, 3, 2, 4])
  | .k23p, 2, 3 => ([2, 3], [2, 4, 1, 3])
  | .k23p, 2, 4 => ([2, 4], [2, 3, 1, 4])
  | .k23p, 3, 4 => ([3, 4], [3, 1, 4])
  | _, _, _ => ([], [])

private def chkCorePair (ck : CoreKind) (i j : Nat) : Bool :=
  let (p1, p2) := corePairPaths ck i j
  pathWF ck.size p1 i j && pathWF ck.size p2 i j &&
  match edgesSum ck.adj p1 0, edgesSum ck.adj p2 0 with
  | some w1, some w2 => !Nat.beq w1 w2
  | _, _ => false

private lemma chkCorePair_ok (ck : CoreKind) (i j : Fin ck.size) (hij : i.val < j.val)
    (hnd : ¬ (ck = .diamond ∧ i.val = 0 ∧ j.val = 1)) :
    chkCorePair ck i.val j.val = true := by
  cases ck <;> fin_cases i <;> fin_cases j <;> revert hij hnd <;> decide

private lemma core_pair_twoPath_lt_one {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {ck : CoreKind} {Vcore : Finset (Fin n)} {f : Fin ck.size → Fin n}
    (hcore : IsCore G w 1 ck Vcore f) {i j : Fin ck.size} (hij : i.val < j.val)
    (hnd : ¬ (ck = .diamond ∧ i.val = 0 ∧ j.val = 1)) :
    TwoPath G w Vcore (f i) (f j) := by
  have hchk := chkCorePair_ok ck i j hij hnd
  unfold chkCorePair at hchk
  set pp := corePairPaths ck i.val j.val
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hwf1, hwf2⟩, hmatch⟩ := hchk
  cases hs1 : edgesSum ck.adj pp.1 0 with
  | none => rw [hs1] at hmatch; simp at hmatch
  | some w1 =>
    cases hs2 : edgesSum ck.adj pp.2 0 with
    | none => rw [hs1, hs2] at hmatch; simp at hmatch
    | some w2 =>
      rw [hs1, hs2] at hmatch
      have hw12 : w1 ≠ w2 := by simpa [Bool.not_eq_true', nat_beq_false] using hmatch
      have hw1_lt : w1 < 3 := edgesSum_lt_three (by omega) hs1
      have hw2_lt : w2 < 3 := edgesSum_lt_three (by omega) hs2
      have R := isCore_realizer_one hcore
      obtain ⟨q1, hq1, hi1, hwt1⟩ := lift_pathWF R i.isLt j.isLt hwf1 hs1
      obtain ⟨q2, hq2, hi2, hwt2⟩ := lift_pathWF R i.isLt j.isLt hwf2 hs2
      refine ⟨q1, q2, hq1, hi1, hq2, hi2, ?_⟩
      rw [hwt1, hwt2]
      intro heq
      apply hw12
      have := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hw1_lt, ZMod.val_natCast_of_lt hw2_lt] at this
      exact this

lemma core_pair_twoPath {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {ck : CoreKind} {Vcore : Finset (Fin n)} {f : Fin ck.size → Fin n}
    (hcore : IsCore G w c ck Vcore f) {i j : Fin ck.size} (hij : i ≠ j)
    (hnd : ¬ (ck = .diamond ∧ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)))) :
    TwoPath G w Vcore (f i) (f j) := by
  have aux : ∀ (w' : Sym2 (Fin n) → ZMod 3), IsCore G w' 1 ck Vcore f → TwoPath G w' Vcore (f i) (f j) := by
    intro w' hc1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact core_pair_twoPath_lt_one hc1 hlt (fun ⟨h1, h2, h3⟩ => hnd ⟨h1, Or.inl ⟨h2, h3⟩⟩)
    · exact twoPath_symm (core_pair_twoPath_lt_one hc1 hgt (fun ⟨h1, h2, h3⟩ => hnd ⟨h1, Or.inr ⟨h3, h2⟩⟩))
  rcases zmod3_cases c with rfl | rfl | rfl
  · exact (hcore.1 rfl).elim
  · exact aux w hcore
  · apply twoPath_neg
    have hcore' : IsCore G (fun e => -w e) 1 ck Vcore f := by
      obtain ⟨_, hinj, hV, hadj⟩ := hcore
      refine ⟨by decide, hinj, hV, fun a b => ⟨(hadj a b).1, fun hne => ?_⟩⟩
      have hw := (hadj a b).2 hne
      split_ifs at hw ⊢
      · dsimp only; simp [hw]
      · dsimp only; rw [hw]; decide
    exact aux (fun e => -w e) hcore'

-- Pendant list helpers
lemma isAdjInList_symm {α : Type} {x y : α} :
    ∀ {L : List α}, IsAdjInList x y L → IsAdjInList y x L
  | [], h => h
  | [_], h => h
  | _ :: _ :: _, Or.inl ⟨h1, h2⟩ => Or.inr (Or.inl ⟨h2, h1⟩)
  | _ :: _ :: _, Or.inr (Or.inl ⟨h1, h2⟩) => Or.inl ⟨h2, h1⟩
  | _ :: _ :: _, Or.inr (Or.inr h) => Or.inr (Or.inr (isAdjInList_symm h))

lemma isAdjInList_mem {α : Type} {x y : α} :
    ∀ {L : List α}, IsAdjInList x y L → x ∈ L ∧ y ∈ L
  | [], h => h.elim
  | [_], h => h.elim
  | _ :: _ :: _, Or.inl ⟨rfl, rfl⟩ => ⟨by simp, by simp⟩
  | _ :: _ :: _, Or.inr (Or.inl ⟨rfl, rfl⟩) => ⟨by simp, by simp⟩
  | _ :: _ :: _, Or.inr (Or.inr h) =>
      let ⟨hx, hy⟩ := isAdjInList_mem h
      ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

lemma isAdjInList_append_iff {α : Type} {x y : α} :
    ∀ (L₁ : List α) (a : α) (L₂ : List α),
      IsAdjInList x y (L₁ ++ a :: L₂) ↔ IsAdjInList x y (L₁ ++ [a]) ∨ IsAdjInList x y (a :: L₂)
  | [], _, _ => by simp [IsAdjInList]
  | [b], a, L₂ => by
    simp only [List.singleton_append, IsAdjInList]
    tauto
  | b :: c :: rest, a, L₂ => by
    have ih := isAdjInList_append_iff (x := x) (y := y) (c :: rest) a L₂
    simp only [List.cons_append] at ih ⊢
    simp only [IsAdjInList]
    rw [ih]
    tauto

lemma isAdjInList_walk {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} :
    ∀ (a : Fin n) (L : List (Fin n)),
      (a :: L).Nodup → (∀ z ∈ a :: L, z ∈ U) →
      (∀ x y, IsAdjInList x y (a :: L) → G.Adj x y) →
      ∃ p : G.Walk a ((a :: L).getLast (List.cons_ne_nil _ _)),
        p.IsPath ∧ InSet U p ∧ p.support = a :: L
  | a, [], _, hmem, _ =>
    ⟨Walk.nil, Walk.IsPath.nil, inSet_nil (hmem a (by simp)), rfl⟩
  | a, b :: rest, hnd, hmem, hadj => by
    have hnd_s := List.nodup_cons.mp hnd
    have hab : G.Adj a b := hadj a b (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨q, hq, hiq, hsup⟩ := isAdjInList_walk b rest hnd_s.2
      (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
      (fun x y h => hadj x y (Or.inr (Or.inr h)))
    have ha_not : a ∉ q.support := by rw [hsup]; exact hnd_s.1
    have hgl : (b :: rest).getLast (List.cons_ne_nil _ _) = (a :: b :: rest).getLast (List.cons_ne_nil _ _) :=
      (List.getLast_cons (List.cons_ne_nil b rest)).symm
    let p0 : G.Walk a ((a :: b :: rest).getLast (List.cons_ne_nil _ _)) :=
      (Walk.cons hab q).copy rfl hgl
    refine ⟨p0, (Walk.isPath_def _).mpr (by simpa [p0, Walk.support_cons, hsup] using hnd), ?_, ?_⟩
    · intro z hz
      have hz' : z ∈ (Walk.cons hab q).support := by simpa [p0] using hz
      exact inSet_cons (hmem a (by simp)) hiq z hz'
    · simp [p0, Walk.support_cons, hsup]

lemma isAdjInList_head_neighbors {α : Type} {a b : α} {rest : List α}
    (hnd : (a :: b :: rest).Nodup) (y : α) :
    IsAdjInList a y (a :: b :: rest) ↔ y = b := by
  have h1 := List.nodup_cons.mp hnd
  constructor
  · rintro (⟨_, rfl⟩ | ⟨rfl, _⟩ | h)
    · rfl
    · exact (h1.1 (by simp)).elim
    · exact (h1.1 (isAdjInList_mem h).1).elim
  · rintro rfl
    exact Or.inl ⟨rfl, rfl⟩

lemma isAdjInList_last_neighbors {α : Type} :
    ∀ (a : α) (rest : List α) (hnd : (a :: rest).Nodup) (hlast : rest ≠ []) (y : α),
      IsAdjInList ((a :: rest).getLast (List.cons_ne_nil _ _)) y (a :: rest) ↔
        y = (a :: rest).dropLast.getLast (by cases rest with | nil => exact (hlast rfl).elim | cons _ _ => simp)
  | a, [], _, hlast, _ => (hlast rfl).elim
  | a, [b], hnd, _, y => by
    have h1 := List.nodup_cons.mp hnd
    have hab : a ≠ b := fun h => h1.1 (by simp [h])
    change IsAdjInList b y [a, b] ↔ y = a
    constructor
    · rintro (⟨h, _⟩ | ⟨_, rfl⟩ | h)
      · exact (hab h.symm).elim
      · rfl
      · exact h.elim
    · intro hy; rw [hy]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | a, b :: c :: rest, hnd, _, y => by
    have h1 := List.nodup_cons.mp hnd
    have hgl_mem : (b :: c :: rest).getLast (List.cons_ne_nil _ _) ∈ b :: c :: rest :=
      List.getLast_mem _
    have hne_a : (b :: c :: rest).getLast (List.cons_ne_nil _ _) ≠ a := fun h => h1.1 (h ▸ hgl_mem)
    have h2 := List.nodup_cons.mp h1.2
    have hgl_mem' : (c :: rest).getLast (List.cons_ne_nil _ _) ∈ c :: rest := List.getLast_mem _
    have hne_b : (b :: c :: rest).getLast (List.cons_ne_nil _ _) ≠ b := by
      simp only [List.getLast_cons_cons]
      intro h; exact h2.1 (h ▸ hgl_mem')
    have ih := isAdjInList_last_neighbors b (c :: rest) h1.2 (List.cons_ne_nil _ _) y
    have hgl_eq : (a :: b :: c :: rest).getLast (List.cons_ne_nil _ _) =
        (b :: c :: rest).getLast (List.cons_ne_nil _ _) :=
      List.getLast_cons (List.cons_ne_nil _ _)
    have hdl_eq : (a :: b :: c :: rest).dropLast.getLast (by simp) =
        (b :: c :: rest).dropLast.getLast (by simp) := by
      have hne_dl : (b :: c :: rest).dropLast ≠ [] := by simp
      change (a :: (b :: c :: rest).dropLast).getLast _ = _
      exact List.getLast_cons hne_dl
    rw [hgl_eq, hdl_eq, ← ih]
    simp only [IsAdjInList]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | h)
      · exact (hne_a h).elim
      · exact (hne_b h).elim
      · exact h
    · exact fun h => Or.inr (Or.inr h)

lemma corePendant_degU_core {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {ck : CoreKind} {Vcore U : Finset (Fin n)} {f : Fin ck.size → Fin n}
    {tail : List (Fin n)}
    (hcore : IsCore G w c ck Vcore f)
    (hnd : tail.Nodup) (hdis : ∀ z ∈ tail, z ∉ Vcore)
    (hU : U = Vcore ∪ tail.toFinset)
    (hedg : ∀ x ∈ U, ∀ y ∈ U, (x ∉ Vcore ∨ y ∉ Vcore) →
      (G.Adj x y ↔ IsAdjInList x y (f ck.rootIdx :: tail)))
    (i : Fin ck.size) :
    degU G U (f i) = ck.deg i.val + if tail ≠ [] ∧ i = ck.rootIdx then 1 else 0 := by
  have hfiV : f i ∈ Vcore := isCore_mem hcore i
  have hfiU : f i ∈ U := hU ▸ mem_union_left _ hfiV
  have hnd_all : (f ck.rootIdx :: tail).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hdis _ h (isCore_mem hcore ck.rootIdx), hnd⟩
  have hpart : U.filter (G.Adj (f i)) =
      (Vcore.filter (G.Adj (f i))) ∪ (tail.toFinset.filter (G.Adj (f i))) := by
    rw [hU, filter_union]
  have hdj : Disjoint (Vcore.filter (G.Adj (f i))) (tail.toFinset.filter (G.Adj (f i))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact hdis z (List.mem_toFinset.mp (mem_filter.mp hz2).1) (mem_filter.mp hz1).1
  unfold degU
  rw [hpart, card_union_of_disjoint hdj]
  have hcore_d : (Vcore.filter (G.Adj (f i))).card = ck.deg i.val := isCore_degU hcore i
  rw [hcore_d]
  congr 1
  cases tail with
  | nil => simp
  | cons p1 rest =>
    by_cases hi : i = ck.rootIdx
    · subst hi
      rw [if_pos ⟨List.cons_ne_nil _ _, rfl⟩]
      have hsing : (p1 :: rest).toFinset.filter (G.Adj (f ck.rootIdx)) = {p1} := by
        ext z
        simp only [mem_filter, List.mem_toFinset, mem_singleton]
        constructor
        · rintro ⟨hz_t, hadj⟩
          have hzU : z ∈ U := hU ▸ mem_union_right _ (List.mem_toFinset.mpr hz_t)
          have hzl := (hedg _ hfiU _ hzU (Or.inr (hdis z hz_t))).mp hadj
          exact (isAdjInList_head_neighbors hnd_all z).mp hzl
        · intro hz
          rw [hz]
          have hp1_t : p1 ∈ p1 :: rest := by simp
          refine ⟨hp1_t, (hedg _ hfiU _ (hU ▸ mem_union_right _ (List.mem_toFinset.mpr hp1_t))
            (Or.inr (hdis p1 hp1_t))).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      rw [hsing, card_singleton]
    · rw [if_neg (by simp [hi])]
      have hemp : (p1 :: rest).toFinset.filter (G.Adj (f i)) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro y hy
        obtain ⟨hy_t, hadj⟩ := mem_filter.mp hy
        have hy_t' := List.mem_toFinset.mp hy_t
        have hyU : y ∈ U := hU ▸ mem_union_right _ hy_t
        have hyl := (hedg _ hfiU _ hyU (Or.inr (hdis y hy_t'))).mp hadj
        have hfi_mem := (isAdjInList_mem hyl).1
        rcases List.mem_cons.mp hfi_mem with heq | hmem_t
        · exact hi (hcore.2.1 heq)
        · exact hdis _ hmem_t hfiV
      rw [hemp, card_empty]

lemma corePendant_not_minDeg4 {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} (hcp : ConfigCorePendant G w U) :
    ¬ ∀ u ∈ U, 4 ≤ degU G U u := by
  intro h4
  obtain ⟨c, ck, Vcore, f, tail, hcore, hnd, hdis, hU, hedg⟩ := hcp
  have h1_lt : 1 < ck.size := by cases ck <;> decide
  let i1 : Fin ck.size := ⟨1, h1_lt⟩
  have hne : i1 ≠ ck.rootIdx := by
    intro h
    have := congrArg Fin.val h
    simp [i1, CoreKind.rootIdx] at this
  have hd := corePendant_degU_core hcore hnd hdis hU hedg i1
  rw [if_neg (by simp [hne]), add_zero] at hd
  have hle3 : ck.deg 1 ≤ 3 := by cases ck <;> decide
  have hge4 := h4 (f i1) (hU ▸ mem_union_left _ (isCore_mem hcore i1))
  change degU G U (f i1) = ck.deg 1 at hd
  omega

end FiveStateCore

/-! ### Section 6a: Table Wrapper Lemmas & Core/Pendant Discharges -/

section TableWrappers

variable {n : ℕ}

lemma sound_pool_list {k : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {m : Fin n → ℕ} {f : Fin k → Fin n} {adj : Nat → Nat → Nat}
    {m_nat : Nat → Nat} {vIdx : Nat} {pl : List Wit}
    (hno : NoZeroCycle G w) (R : EdgeRealizer G w U f adj)
    (hm : ∀ i : Fin k, m_nat i.val ≤ m (f i)) (hv : vIdx < k)
    (hwf : pl.all (witWFNoP2 k vIdx) = true)
    (hany : pl.any (fastCheck adj m_nat) = true) :
    Close4 G w U m := by
  obtain ⟨wit, hmem, hchk⟩ := List.any_eq_true.mp hany
  exact sound_fastCheck_close hno R hm hv (List.all_eq_true.mp hwf wit hmem) hchk

noncomputable def edgeCode (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3) (v u : Fin n) : Nat :=
  if G.Adj v u then (w s(v, u)).val + 1 else 0

lemma edgeCode_lt4 (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3) (v u : Fin n) :
    edgeCode G w v u < 4 := by
  unfold edgeCode
  split_ifs
  · have := (w s(v, u)).val_lt; omega
  · omega

lemma edgeCode_eq_zero_iff (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3) (v u : Fin n) :
    edgeCode G w v u = 0 ↔ ¬ G.Adj v u := by
  unfold edgeCode
  split_ifs with h
  · simp [h]
  · simp [h]

lemma edgeCode_ne_zero {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3} {v u : Fin n}
    (h : edgeCode G w v u ≠ 0) :
    G.Adj v u ∧ w s(v, u) = ((edgeCode G w v u - 1 : Nat) : ZMod 3) := by
  unfold edgeCode at h ⊢
  split_ifs at h ⊢ with hadj
  · exact ⟨hadj, by simp⟩
  · exact (h rfl).elim

lemma nz_edgeCode (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3) (v u : Fin n) :
    nz (edgeCode G w v u) = if G.Adj v u then 1 else 0 := by
  unfold nz
  by_cases h : G.Adj v u
  · have hne : edgeCode G w v u ≠ 0 := fun h0 => (edgeCode_eq_zero_iff G w v u).mp h0 h
    rw [if_pos h, if_neg (fun hb => hne (nat_beq_true.mp hb))]
  · have h0 : edgeCode G w v u = 0 := (edgeCode_eq_zero_iff G w v u).mpr h
    rw [if_neg h, if_pos (nat_beq_true.mpr h0)]

lemma isCore_to_one {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {ck : CoreKind} {Vcore : Finset (Fin n)} {f : Fin ck.size → Fin n}
    (hcore : IsCore G w c ck Vcore f) :
    (c = 1 ∧ IsCore G w 1 ck Vcore f) ∨ (c = 2 ∧ IsCore G (fun e => -w e) 1 ck Vcore f) := by
  rcases zmod3_cases c with rfl | rfl | rfl
  · exact (hcore.1 rfl).elim
  · exact Or.inl ⟨rfl, hcore⟩
  · right
    refine ⟨rfl, by decide, hcore.2.1, hcore.2.2.1, fun i j => ⟨(hcore.2.2.2 i j).1, fun hne => ?_⟩⟩
    have hw := (hcore.2.2.2 i j).2 hne
    split_ifs at hw ⊢
    · dsimp only; simp [hw]
    · dsimp only; rw [hw]; decide

lemma core_adj_val_1_or_2 (ck : CoreKind) (a b : Fin ck.size) :
    ck.adj a.val b.val ≠ 0 → ck.adj a.val b.val = 1 ∨ ck.adj a.val b.val = 2 := by
  cases ck <;> fin_cases a <;> fin_cases b <;> simp [CoreKind.adj, adjDiamond, adjK4, adjK23p]

-- Helper to build EdgeRealizer on core + v (size 5 for diamond/k4, size 6 for k23p)
private def addV4Fun {n : ℕ} (f : Fin 4 → Fin n) (v : Fin n) : Fin 5 → Fin n
  | ⟨i, _⟩ => if h : i < 4 then f ⟨i, h⟩ else v

private def addV5Fun {n : ℕ} (f : Fin 5 → Fin n) (v : Fin n) : Fin 6 → Fin n
  | ⟨i, _⟩ => if h : i < 5 then f ⟨i, h⟩ else v

private lemma addV4Fun_inj {f : Fin 4 → Fin n} {v : Fin n}
    (hinj : Function.Injective f) (hv : ∀ i : Fin 4, v ≠ f i) :
    Function.Injective (addV4Fun f v) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ heq
  simp only [addV4Fun] at heq
  split_ifs at heq with h1 h2 h2
  · have := hinj heq; exact Fin.ext (congrArg (Fin.val (n := 4)) this)
  · exact (hv ⟨a, h1⟩ heq.symm).elim
  · exact (hv ⟨b, h2⟩ heq).elim
  · exact Fin.ext (show a = b by omega)

private lemma addV5Fun_inj {f : Fin 5 → Fin n} {v : Fin n}
    (hinj : Function.Injective f) (hv : ∀ i : Fin 5, v ≠ f i) :
    Function.Injective (addV5Fun f v) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ heq
  simp only [addV5Fun] at heq
  split_ifs at heq with h1 h2 h2
  · have := hinj heq; exact Fin.ext (congrArg (Fin.val (n := 5)) this)
  · exact (hv ⟨a, h1⟩ heq.symm).elim
  · exact (hv ⟨b, h2⟩ heq).elim
  · exact Fin.ext (show a = b by omega)

private noncomputable def mkAddV4Realizer {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {ck : CoreKind} (hsz : ck.size = 4) {Vcore U : Finset (Fin n)}
    {f : Fin ck.size → Fin n} {v : Fin n}
    (hcore : IsCore G w 1 ck Vcore f) (hVsub : Vcore ⊆ U) (hvU : v ∈ U) (hvnot : v ∉ Vcore) :
    let f4 : Fin 4 → Fin n := fun i => f (i.cast hsz.symm)
    EdgeRealizer G w U (addV4Fun f4 v)
      (adjAddV4 ck.adj (edgeCode G w v (f4 0)) (edgeCode G w v (f4 1))
        (edgeCode G w v (f4 2)) (edgeCode G w v (f4 3))) := by
  intro f4
  have hf4_inj : Function.Injective f4 := fun a b h =>
    Fin.ext (congrArg (Fin.val (n := ck.size)) (hcore.2.1 h))
  have hf4_mem : ∀ i : Fin 4, f4 i ∈ Vcore := fun i => isCore_mem hcore _
  refine EdgeRealizer.ofDirect (by omega)
    (addV4Fun_inj hf4_inj (fun i heq => hvnot (heq ▸ hf4_mem i)))
    (fun ⟨i, _⟩ => by
      simp only [addV4Fun]; split_ifs with h
      · exact hVsub (hf4_mem _)
      · exact hvU)
    (fun ⟨a, ha⟩ ⟨b, hb⟩ hne => ?_)
  simp only [adjAddV4, addV4Fun] at hne ⊢
  by_cases ha4 : a < 4
  · by_cases hb4 : b < 4
    · rw [dif_pos ha4, dif_pos hb4]
      have ha4b : Nat.blt a 4 = true := Nat.blt_eq.mpr ha4
      have hb4b : Nat.blt b 4 = true := Nat.blt_eq.mpr hb4
      simp only [ha4b, hb4b, Bool.and_self, ↓reduceIte] at hne ⊢
      let ia : Fin ck.size := ⟨a, hsz ▸ ha4⟩
      let ib : Fin ck.size := ⟨b, hsz ▸ hb4⟩
      have hspec := hcore.2.2.2 ia ib
      refine ⟨hspec.1.mpr hne, ?_⟩
      have hw := hspec.2 hne
      rcases core_adj_val_1_or_2 ck ia ib hne with h1 | h2
      · rw [if_pos h1] at hw; rw [h1]; exact hw
      · rw [if_neg (by omega)] at hw; rw [h2]; exact hw
    · have hb_eq : b = 4 := by omega
      subst hb_eq
      rw [dif_pos ha4, dif_neg (by omega)]
      have h1 : (Nat.blt a 4 && Nat.blt 4 4) = false := by
        have : Nat.blt 4 4 = false := by decide
        rw [this, Bool.and_false]
      have h2 : Nat.beq a 4 = false := nat_beq_false.mpr (by omega)
      have h3 : Nat.beq 4 4 = true := nat_beq_true.mpr rfl
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      have hget : patGet4 (edgeCode G w v (f4 0)) (edgeCode G w v (f4 1))
          (edgeCode G w v (f4 2)) (edgeCode G w v (f4 3)) a = edgeCode G w v (f4 ⟨a, ha4⟩) := by
        rcases a with _ | _ | _ | _ | a <;> first | rfl | omega
      rw [hget] at hne ⊢
      obtain ⟨hadj, hw⟩ := edgeCode_ne_zero hne
      exact ⟨hadj.symm, by rw [Sym2.eq_swap]; exact hw⟩
  · have ha_eq : a = 4 := by omega
    subst ha_eq
    by_cases hb4 : b < 4
    · rw [dif_neg (by omega), dif_pos hb4]
      have h1 : (Nat.blt 4 4 && Nat.blt b 4) = false := by
        have : Nat.blt 4 4 = false := by decide
        rw [this, Bool.false_and]
      have h2 : Nat.beq 4 4 = true := nat_beq_true.mpr rfl
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      have hget : patGet4 (edgeCode G w v (f4 0)) (edgeCode G w v (f4 1))
          (edgeCode G w v (f4 2)) (edgeCode G w v (f4 3)) b = edgeCode G w v (f4 ⟨b, hb4⟩) := by
        rcases b with _ | _ | _ | _ | b <;> first | rfl | omega
      rw [hget] at hne ⊢
      exact edgeCode_ne_zero hne
    · have hb_eq : b = 4 := by omega
      subst hb_eq
      simp [Nat.blt_eq, patGet4] at hne

private noncomputable def mkAddV5Realizer {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {Vcore U : Finset (Fin n)} {f : Fin 5 → Fin n} {v : Fin n}
    (hcore : IsCore G w 1 .k23p Vcore f) (hVsub : Vcore ⊆ U) (hvU : v ∈ U) (hvnot : v ∉ Vcore) :
    EdgeRealizer G w U (addV5Fun f v)
      (adjAddV5 adjK23p (edgeCode G w v (f 0)) (edgeCode G w v (f 1))
        (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) (edgeCode G w v (f 4))) := by
  have hf_mem : ∀ i : Fin 5, f i ∈ Vcore := fun i => isCore_mem hcore i
  refine EdgeRealizer.ofDirect (by omega)
    (addV5Fun_inj hcore.2.1 (fun i heq => hvnot (heq ▸ hf_mem i)))
    (fun ⟨i, _⟩ => by
      simp only [addV5Fun]; split_ifs with h
      · exact hVsub (hf_mem _)
      · exact hvU)
    (fun ⟨a, ha⟩ ⟨b, hb⟩ hne => ?_)
  simp only [adjAddV5, addV5Fun] at hne ⊢
  by_cases ha5 : a < 5
  · by_cases hb5 : b < 5
    · rw [dif_pos ha5, dif_pos hb5]
      have ha5b : Nat.blt a 5 = true := Nat.blt_eq.mpr ha5
      have hb5b : Nat.blt b 5 = true := Nat.blt_eq.mpr hb5
      simp only [ha5b, hb5b, Bool.and_self, ↓reduceIte] at hne ⊢
      have hspec := hcore.2.2.2 ⟨a, ha5⟩ ⟨b, hb5⟩
      refine ⟨hspec.1.mpr hne, ?_⟩
      have hw := hspec.2 hne
      rcases core_adj_val_1_or_2 .k23p ⟨a, ha5⟩ ⟨b, hb5⟩ hne with h1 | h2
      · rw [if_pos h1] at hw
        have h1' : adjK23p a b = 1 := h1
        rw [h1']; exact hw
      · rw [if_neg (by omega)] at hw
        have h2' : adjK23p a b = 2 := h2
        rw [h2']; exact hw
    · have hb_eq : b = 5 := by omega
      subst hb_eq
      rw [dif_pos ha5, dif_neg (by omega)]
      have h1 : (Nat.blt a 5 && Nat.blt 5 5) = false := by
        have : Nat.blt 5 5 = false := by decide
        rw [this, Bool.and_false]
      have h2 : Nat.beq a 5 = false := nat_beq_false.mpr (by omega)
      have h3 : Nat.beq 5 5 = true := nat_beq_true.mpr rfl
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      have hget : patGet5 (edgeCode G w v (f 0)) (edgeCode G w v (f 1))
          (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) (edgeCode G w v (f 4)) a =
          edgeCode G w v (f ⟨a, ha5⟩) := by
        rcases a with _ | _ | _ | _ | _ | a <;> first | rfl | omega
      rw [hget] at hne ⊢
      obtain ⟨hadj, hw⟩ := edgeCode_ne_zero hne
      exact ⟨hadj.symm, by rw [Sym2.eq_swap]; exact hw⟩
  · have ha_eq : a = 5 := by omega
    subst ha_eq
    by_cases hb5 : b < 5
    · rw [dif_neg (by omega), dif_pos hb5]
      have h1 : (Nat.blt 5 5 && Nat.blt b 5) = false := by
        have : Nat.blt 5 5 = false := by decide
        rw [this, Bool.false_and]
      have h2 : Nat.beq 5 5 = true := nat_beq_true.mpr rfl
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      have hget : patGet5 (edgeCode G w v (f 0)) (edgeCode G w v (f 1))
          (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) (edgeCode G w v (f 4)) b =
          edgeCode G w v (f ⟨b, hb5⟩) := by
        rcases b with _ | _ | _ | _ | _ | b <;> first | rfl | omega
      rw [hget] at hne ⊢
      exact edgeCode_ne_zero hne
    · have hb_eq : b = 5 := by omega
      subst hb_eq
      simp [Nat.blt_eq, patGet5] at hne

-- Extract individual WF proofs from allPoolsWF (grpChk0.1)
private lemma wf_L0_cut_diamond : pt_L0_cut_diamond.all (witWF 5 4) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_L0_sin_diamond : pt_L0_sin_diamond.all (witWFNoP2 5 4) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_L0_d3_diamond : pt_L0_d3_diamond.all (witWFNoP2 5 4) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_L0_cut_k4 : pt_L0_cut_k4.all (witWF 5 4) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_L0_sin_k4 : pt_L0_sin_k4.all (witWFNoP2 5 4) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_L0_d3_k4 : pt_L0_d3_k4.all (witWFNoP2 5 4) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_L0_cut_k23p : pt_L0_cut_k23p.all (witWF 6 5) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_L0_sin_k23p : pt_L0_sin_k23p.all (witWFNoP2 6 5) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_L0_d3_k23p : pt_L0_d3_k23p.all (witWFNoP2 6 5) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_pendBase_sin_diamond : pt_pendBase_sin_diamond.all (witWFNoP2 5 4) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_pendBase_cut_diamond : pt_pendBase_cut_diamond.all (witWF 5 4) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_pendBase_sin_k4 : pt_pendBase_sin_k4.all (witWFNoP2 5 4) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_pendBase_cut_k4 : pt_pendBase_cut_k4.all (witWF 5 4) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_pendBase_sin_k23p : pt_pendBase_sin_k23p.all (witWFNoP2 6 5) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_pendBase_cut_k23p : pt_pendBase_cut_k23p.all (witWF 6 5) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_stalled3_no_vz : pl_stalled3_no_vz.all (witWFNoP2 4 3) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_stalled3_with_vz : pl_stalled3_with_vz.all (witWFNoP2 4 3) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_L1_surv_diamond : pl_L1_surv_diamond.all (witWFNoP2 6 5) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_L1_surv_k4 : pl_L1_surv_k4.all (witWFNoP2 6 5) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_L1_surv_k23p : pl_L1_surv_k23p.all (witWFNoP2 7 6) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_L2_surv_diamond : pl_L2_surv_diamond.all (witWFNoP2 7 6) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_L2_surv_k4 : pl_L2_surv_k4.all (witWFNoP2 7 6) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_L2_surv_k23p : pl_L2_surv_k23p.all (witWFNoP2 8 7) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_subdiv_diamond : pl_subdiv_diamond.all (witWFNoP2 5 4) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_subdiv_k4 : pl_subdiv_k4.all (witWFNoP2 5 4) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_subdiv_k23p : pl_subdiv_k23p.all (witWFNoP2 6 5) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_step3bi_diamond : pl_step3bi_diamond.all (witWFNoP2 5 4) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_step3bi_k4 : pl_step3bi_k4.all (witWFNoP2 5 4) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_step3bi_k23p : pl_step3bi_k23p.all (witWFNoP2 6 5) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_step3bii_5vert : pl_step3bii_5vert.all (witWFNoP2 5 4) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto
private lemma wf_deg2_tri_diamond_w0 : pl_deg2_tri_diamond_w0.all (witWFNoP2 7 6) = true := by
  have h := grpChk0.1; unfold allPoolsWF at h; simp only [Bool.and_eq_true] at h; tauto

end TableWrappers

/-! ### Section 6b: Core/Pendant Discharges and Cut-Vertex Splitting -/

section CorePendantDischarges

variable {n : ℕ}

private lemma core4_deg_sum {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {Vcore : Finset (Fin n)} {f : Fin 4 → Fin n} {v : Fin n}
    (hinj : Function.Injective f) (hV : Vcore = Finset.univ.image f) :
    (Vcore.filter (G.Adj v)).card =
      nz (edgeCode G w v (f 0)) + nz (edgeCode G w v (f 1)) +
      nz (edgeCode G w v (f 2)) + nz (edgeCode G w v (f 3)) := by
  rw [hV, filter_image, card_image_of_injective _ hinj, Finset.card_filter]
  rw [Fin.sum_univ_four]
  simp only [nz_edgeCode]

private lemma core5_deg_sum {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {Vcore : Finset (Fin n)} {f : Fin 5 → Fin n} {v : Fin n}
    (hinj : Function.Injective f) (hV : Vcore = Finset.univ.image f) :
    (Vcore.filter (G.Adj v)).card =
      nz (edgeCode G w v (f 0)) + nz (edgeCode G w v (f 1)) +
      nz (edgeCode G w v (f 2)) + nz (edgeCode G w v (f 3)) +
      nz (edgeCode G w v (f 4)) := by
  rw [hV, filter_image, card_image_of_injective _ hinj, Finset.card_filter]
  rw [Fin.sum_univ_five]
  simp only [nz_edgeCode]

private lemma any4nz_of_exists {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {Vcore : Finset (Fin n)} {f : Fin 4 → Fin n} {v : Fin n}
    (hV : Vcore = Finset.univ.image f) (hex : ∃ u ∈ Vcore, G.Adj v u) :
    any4nz (edgeCode G w v (f 0)) (edgeCode G w v (f 1))
      (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) = true := by
  obtain ⟨u, hu, hadj⟩ := hex
  rw [hV, mem_image] at hu
  obtain ⟨⟨i, hi⟩, _, rfl⟩ := hu
  have hne : edgeCode G w v (f ⟨i, hi⟩) ≠ 0 := fun h0 => (edgeCode_eq_zero_iff G w v (f ⟨i, hi⟩)).mp h0 hadj
  have hbf : Nat.beq (edgeCode G w v (f ⟨i, hi⟩)) 0 = false := nat_beq_false.mpr hne
  rcases i with _ | _ | _ | _ | i
  · simp [any4nz]; exact Or.inl (Or.inl (Or.inl hbf))
  · simp [any4nz]; exact Or.inl (Or.inl (Or.inr hbf))
  · simp [any4nz]; exact Or.inl (Or.inr hbf)
  · simp [any4nz]; exact Or.inr hbf
  · omega

private lemma any5nz_of_exists {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {Vcore : Finset (Fin n)} {f : Fin 5 → Fin n} {v : Fin n}
    (hV : Vcore = Finset.univ.image f) (hex : ∃ u ∈ Vcore, G.Adj v u) :
    any5nz (edgeCode G w v (f 0)) (edgeCode G w v (f 1))
      (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) (edgeCode G w v (f 4)) = true := by
  obtain ⟨u, hu, hadj⟩ := hex
  rw [hV, mem_image] at hu
  obtain ⟨⟨i, hi⟩, _, rfl⟩ := hu
  have hne : edgeCode G w v (f ⟨i, hi⟩) ≠ 0 := fun h0 => (edgeCode_eq_zero_iff G w v (f ⟨i, hi⟩)).mp h0 hadj
  have hbf : Nat.beq (edgeCode G w v (f ⟨i, hi⟩)) 0 = false := nat_beq_false.mpr hne
  rcases i with _ | _ | _ | _ | _ | i
  · simp [any5nz]; exact Or.inl (Or.inl (Or.inl (Or.inl hbf)))
  · simp [any5nz]; exact Or.inl (Or.inl (Or.inl (Or.inr hbf)))
  · simp [any5nz]; exact Or.inl (Or.inl (Or.inr hbf))
  · simp [any5nz]; exact Or.inl (Or.inr hbf)
  · simp [any5nz]; exact Or.inr hbf
  · omega

private lemma mCut4_le {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {ck : CoreKind} (hsz : ck.size = 4) {Vcore U : Finset (Fin n)}
    {f : Fin ck.size → Fin n} {v : Fin n}
    (hcore : IsCore G w 1 ck Vcore f) (hv : v ∈ U) (hsub : Vcore ⊆ U.erase v)
    (hno_out : ∀ a ∈ Vcore, ∀ b ∈ U.erase v, b ∉ Vcore → ¬ G.Adj a b) :
    let f4 : Fin 4 → Fin n := fun i => f (i.cast hsz.symm)
    ∀ i : Fin 5, mCut4 ck.deg (edgeCode G w v (f4 0)) (edgeCode G w v (f4 1))
      (edgeCode G w v (f4 2)) (edgeCode G w v (f4 3)) i.val ≤ defM G U (addV4Fun f4 v i) := by
  intro f4 ⟨i, hi⟩
  simp only [mCut4, addV4Fun]
  by_cases hi4 : i < 4
  · rw [if_pos (Nat.blt_eq.mpr hi4), dif_pos hi4]
    have hget : patGet4 (edgeCode G w v (f4 0)) (edgeCode G w v (f4 1))
        (edgeCode G w v (f4 2)) (edgeCode G w v (f4 3)) i = edgeCode G w v (f4 ⟨i, hi4⟩) := by
      rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
    rw [hget, nz_edgeCode]
    let j : Fin ck.size := (⟨i, hi4⟩ : Fin 4).cast hsz.symm
    have hd := degU_comp_add hv hsub hno_out (isCore_mem hcore j)
    have hc := isCore_degU hcore j
    change degU G U (f4 ⟨i, hi4⟩) = degU G Vcore (f4 ⟨i, hi4⟩) + if G.Adj v (f4 ⟨i, hi4⟩) then 1 else 0 at hd
    change degU G Vcore (f4 ⟨i, hi4⟩) = ck.deg i at hc
    unfold defM
    rw [hd, hc]
    omega
  · rw [if_neg (by simp [Nat.blt_eq]; omega), dif_neg hi4]
    omega

private lemma mCut5_le {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {Vcore U : Finset (Fin n)} {f : Fin 5 → Fin n} {v : Fin n}
    (hcore : IsCore G w 1 .k23p Vcore f) (hv : v ∈ U) (hsub : Vcore ⊆ U.erase v)
    (hno_out : ∀ a ∈ Vcore, ∀ b ∈ U.erase v, b ∉ Vcore → ¬ G.Adj a b) :
    ∀ i : Fin 6, mCut5 degK23p (edgeCode G w v (f 0)) (edgeCode G w v (f 1))
      (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) (edgeCode G w v (f 4)) i.val ≤
      defM G U (addV5Fun f v i) := by
  intro ⟨i, hi⟩
  simp only [mCut5, addV5Fun]
  by_cases hi5 : i < 5
  · rw [if_pos (Nat.blt_eq.mpr hi5), dif_pos hi5]
    have hget : patGet5 (edgeCode G w v (f 0)) (edgeCode G w v (f 1))
        (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) (edgeCode G w v (f 4)) i =
        edgeCode G w v (f ⟨i, hi5⟩) := by
      rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega
    rw [hget, nz_edgeCode]
    have hd := degU_comp_add hv hsub hno_out (isCore_mem hcore ⟨i, hi5⟩)
    have hc := isCore_degU hcore ⟨i, hi5⟩
    unfold defM
    rw [hd, hc]
    change 4 - degK23p i - (if G.Adj v (f ⟨i, hi5⟩) then 1 else 0) ≤
      4 - (degK23p i + if G.Adj v (f ⟨i, hi5⟩) then 1 else 0)
    omega
  · rw [if_neg (by simp [Nat.blt_eq]; omega), dif_neg hi5]
    omega

-- 1. close_L0_cut (for c = 1, then general c)
private lemma close_L0_cut_one {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {ck : CoreKind} {Vcore U : Finset (Fin n)} {f : Fin ck.size → Fin n} {v : Fin n}
    (hno : NoZeroCycle G w) (hcore : IsCore G w 1 ck Vcore f)
    (hv : v ∈ U) (hsub : Vcore ⊆ U.erase v)
    (hno_out : ∀ a ∈ Vcore, ∀ b ∈ U.erase v, b ∉ Vcore → ¬ G.Adj a b)
    (hex : ∃ u ∈ Vcore, G.Adj v u) :
    Close4 G w U (defM G U) ∨ ∃ x ∈ Vcore, 1 ≤ defM G U x ∧ TwoPath G w (insert v Vcore) v x := by
  have hvnot : v ∉ Vcore := fun h => (notMem_erase v U) (hsub h)
  have hsubI : insert v Vcore ⊆ U := insert_subset hv (hsub.trans (erase_subset _ _))
  have finish : Close4 G w (insert v Vcore) (defM G U) ∨
      (∃ x ∈ insert v Vcore, x ≠ v ∧ 1 ≤ defM G U x ∧ TwoPath G w (insert v Vcore) v x) →
      Close4 G w U (defM G U) ∨ ∃ x ∈ Vcore, 1 ≤ defM G U x ∧ TwoPath G w (insert v Vcore) v x := by
    rintro (h4 | ⟨x, hxI, hxv, hmx, htp⟩)
    · left
      rcases h4 with ⟨x, hx, h⟩ | ⟨x, hx, y, hy, hne, h1, h2⟩ |
        ⟨x, hx, y, hy, hne, h1, h2, htp⟩ | ⟨x, hx, y, hy, hne, h1, h2, htp⟩
      · exact Or.inl ⟨x, hsubI hx, h⟩
      · exact Or.inr (Or.inl ⟨x, hsubI hx, y, hsubI hy, hne, h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨x, hsubI hx, y, hsubI hy, hne, h1, h2, twoPath_mono hsubI htp⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, hsubI hx, y, hsubI hy, hne, h1, h2, threePath_mono hsubI htp⟩))
    · right
      rcases mem_insert.mp hxI with rfl | hxV
      · exact (hxv rfl).elim
      · exact ⟨x, hxV, hmx, htp⟩
  apply finish
  cases ck with
  | diamond =>
    let p0 := edgeCode G w v (f 0); let p1 := edgeCode G w v (f 1)
    let p2 := edgeCode G w v (f 2); let p3 := edgeCode G w v (f 3)
    have hchk := all4_true (all4_true (all4_true (all4_true grpChk0.2.2.1 (edgeCode_lt4 G w v (f 0)))
      (edgeCode_lt4 G w v (f 1))) (edgeCode_lt4 G w v (f 2))) (edgeCode_lt4 G w v (f 3))
    have hanz : any4nz p0 p1 p2 p3 = true := any4nz_of_exists hcore.2.2.1 hex
    dsimp only [p0, p1, p2, p3] at hanz
    rw [hanz] at hchk; simp only [Bool.not_true, Bool.false_or] at hchk
    have R := mkAddV4Realizer rfl hcore (subset_insert v Vcore) (mem_insert_self v Vcore) hvnot
    have hm := mCut4_le rfl hcore hv hsub hno_out
    have hwf := T4.all_get3 wf_L0_cut_diamond (it_L0_cut_diamond.get4 p0 p1 p2 p3)
    exact sound_fastCheck_cut hno R hm (by omega) hwf hchk
  | k4 =>
    let p0 := edgeCode G w v (f 0); let p1 := edgeCode G w v (f 1)
    let p2 := edgeCode G w v (f 2); let p3 := edgeCode G w v (f 3)
    have hchk := all4_true (all4_true (all4_true (all4_true grpChk1.2.2.1 (edgeCode_lt4 G w v (f 0)))
      (edgeCode_lt4 G w v (f 1))) (edgeCode_lt4 G w v (f 2))) (edgeCode_lt4 G w v (f 3))
    have hanz : any4nz p0 p1 p2 p3 = true := any4nz_of_exists hcore.2.2.1 hex
    dsimp only [p0, p1, p2, p3] at hanz
    rw [hanz] at hchk; simp only [Bool.not_true, Bool.false_or] at hchk
    have R := mkAddV4Realizer rfl hcore (subset_insert v Vcore) (mem_insert_self v Vcore) hvnot
    have hm := mCut4_le rfl hcore hv hsub hno_out
    have hwf := T4.all_get3 wf_L0_cut_k4 (it_L0_cut_k4.get4 p0 p1 p2 p3)
    exact sound_fastCheck_cut hno R hm (by omega) hwf hchk
  | k23p =>
    let p0 := edgeCode G w v (f 0); let p1 := edgeCode G w v (f 1)
    let p2 := edgeCode G w v (f 2); let p3 := edgeCode G w v (f 3); let p4 := edgeCode G w v (f 4)
    have hchk := all4_true (all4_true (all4_true (all4_true (all4_true grpChk0.2.1
      (edgeCode_lt4 G w v (f 0))) (edgeCode_lt4 G w v (f 1)))
      (edgeCode_lt4 G w v (f 2))) (edgeCode_lt4 G w v (f 3))) (edgeCode_lt4 G w v (f 4))
    have hanz : any5nz p0 p1 p2 p3 p4 = true := any5nz_of_exists hcore.2.2.1 hex
    dsimp only [p0, p1, p2, p3, p4] at hanz
    rw [hanz] at hchk; simp only [Bool.not_true, Bool.false_or] at hchk
    have R := mkAddV5Realizer hcore (subset_insert v Vcore) (mem_insert_self v Vcore) hvnot
    have hm := mCut5_le hcore hv hsub hno_out
    have hwf := T4.all_get3 wf_L0_cut_k23p (it_L0_cut_k23p.get5 p0 p1 p2 p3 p4)
    exact sound_fastCheck_cut hno R hm (by omega) hwf hchk

lemma close_L0_cut {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {ck : CoreKind} {Vcore U : Finset (Fin n)} {f : Fin ck.size → Fin n} {v : Fin n}
    (hno : NoZeroCycle G w) (hcore : IsCore G w c ck Vcore f)
    (hv : v ∈ U) (hsub : Vcore ⊆ U.erase v)
    (hno_out : ∀ a ∈ Vcore, ∀ b ∈ U.erase v, b ∉ Vcore → ¬ G.Adj a b)
    (hex : ∃ u ∈ Vcore, G.Adj v u) :
    Close4 G w U (defM G U) ∨ ∃ x ∈ Vcore, 1 ≤ defM G U x ∧ TwoPath G w (insert v Vcore) v x := by
  rcases isCore_to_one hcore with ⟨_, h1⟩ | ⟨_, h2⟩
  · exact close_L0_cut_one hno h1 hv hsub hno_out hex
  · rcases close_L0_cut_one (noZeroCycle_neg hno) h2 hv hsub hno_out hex with h4 | ⟨x, hx, hmx, htp⟩
    · exact Or.inl (close4_neg h4)
    · exact Or.inr ⟨x, hx, hmx, twoPath_neg htp⟩

-- 2. close_L0_sin (when U.erase v = Vcore and v maximizes defM G U)
private lemma mSin4_le {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {ck : CoreKind} (hsz : ck.size = 4) {Vcore U : Finset (Fin n)}
    {f : Fin ck.size → Fin n} {v : Fin n}
    (hcore : IsCore G w 1 ck Vcore f) (hv : v ∈ U) (her : U.erase v = Vcore)
    (hmax : ∀ u ∈ U, defM G U u ≤ defM G U v) :
    let f4 : Fin 4 → Fin n := fun i => f (i.cast hsz.symm)
    ∀ i : Fin 5, mSin4 ck.deg (edgeCode G w v (f4 0)) (edgeCode G w v (f4 1))
      (edgeCode G w v (f4 2)) (edgeCode G w v (f4 3)) i.val ≤ defM G U (addV4Fun f4 v i) := by
  intro f4
  have hsub : Vcore ⊆ U.erase v := by rw [her]
  have hno_out : ∀ a ∈ Vcore, ∀ b ∈ U.erase v, b ∉ Vcore → ¬ G.Adj a b := fun _ _ _ hb hnb => (hnb (her ▸ hb)).elim
  have hcut := mCut4_le hsz hcore hv hsub hno_out
  intro ⟨i, hi⟩
  simp only [mSin4, addV4Fun]
  by_cases hi4 : i < 4
  · rw [if_pos (Nat.blt_eq.mpr hi4), dif_pos hi4]
    have hc := hcut ⟨i, hi⟩
    simpa only [addV4Fun, dif_pos hi4] using hc
  · rw [if_neg (by simp [Nat.blt_eq]; omega), dif_neg hi4]
    have hf4_inj : Function.Injective f4 := fun a b h =>
      Fin.ext (congrArg (Fin.val (n := ck.size)) (hcore.2.1 h))
    have hf4_V : Vcore = Finset.univ.image f4 := by
      rw [hcore.2.2.1]; ext z; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨j.cast hsz, by simp [f4]⟩
      · rintro ⟨j, rfl⟩; exact ⟨j.cast hsz.symm, rfl⟩
    have hdv : degU G U v = nz (edgeCode G w v (f4 0)) + nz (edgeCode G w v (f4 1)) +
        nz (edgeCode G w v (f4 2)) + nz (edgeCode G w v (f4 3)) := by
      have heq : U.filter (G.Adj v) = Vcore.filter (G.Adj v) := by
        rw [← her]; ext z; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨hz, hadj⟩ => ⟨⟨hadj.ne.symm, hz⟩, hadj⟩, fun ⟨⟨_, hz⟩, hadj⟩ => ⟨hz, hadj⟩⟩
      unfold degU; rw [heq]; exact core4_deg_sum hf4_inj hf4_V
    have hm_le : ∀ j : Fin 4, mCut4 ck.deg (edgeCode G w v (f4 0)) (edgeCode G w v (f4 1))
        (edgeCode G w v (f4 2)) (edgeCode G w v (f4 3)) j.val ≤ defM G U v := by
      intro j
      have h1 := hcut ⟨j.val, by omega⟩
      simp only [addV4Fun, dif_pos j.isLt] at h1
      exact h1.trans (hmax (f4 j) (mem_of_mem_erase (hsub (hf4_V ▸ mem_image_of_mem f4 (mem_univ j)))))
    have h0 : mCut4 ck.deg (edgeCode G w v (f4 0)) (edgeCode G w v (f4 1)) (edgeCode G w v (f4 2)) (edgeCode G w v (f4 3)) 0 ≤ defM G U v := hm_le 0
    have h1 : mCut4 ck.deg (edgeCode G w v (f4 0)) (edgeCode G w v (f4 1)) (edgeCode G w v (f4 2)) (edgeCode G w v (f4 3)) 1 ≤ defM G U v := hm_le 1
    have h2 : mCut4 ck.deg (edgeCode G w v (f4 0)) (edgeCode G w v (f4 1)) (edgeCode G w v (f4 2)) (edgeCode G w v (f4 3)) 2 ≤ defM G U v := hm_le 2
    have h3 : mCut4 ck.deg (edgeCode G w v (f4 0)) (edgeCode G w v (f4 1)) (edgeCode G w v (f4 2)) (edgeCode G w v (f4 3)) 3 ≤ defM G U v := hm_le 3
    have hself : 4 - (nz (edgeCode G w v (f4 0)) + nz (edgeCode G w v (f4 1)) +
        nz (edgeCode G w v (f4 2)) + nz (edgeCode G w v (f4 3))) ≤ defM G U v := by
      unfold defM; rw [hdv]
    omega

private lemma mSin5_le {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {Vcore U : Finset (Fin n)} {f : Fin 5 → Fin n} {v : Fin n}
    (hcore : IsCore G w 1 .k23p Vcore f) (hv : v ∈ U) (her : U.erase v = Vcore)
    (hmax : ∀ u ∈ U, defM G U u ≤ defM G U v) :
    ∀ i : Fin 6, mSin5 degK23p (edgeCode G w v (f 0)) (edgeCode G w v (f 1))
      (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) (edgeCode G w v (f 4)) i.val ≤
      defM G U (addV5Fun f v i) := by
  have hsub : Vcore ⊆ U.erase v := by rw [her]
  have hno_out : ∀ a ∈ Vcore, ∀ b ∈ U.erase v, b ∉ Vcore → ¬ G.Adj a b := fun _ _ _ hb hnb => (hnb (her ▸ hb)).elim
  have hcut := mCut5_le hcore hv hsub hno_out
  intro ⟨i, hi⟩
  simp only [mSin5, addV5Fun]
  by_cases hi5 : i < 5
  · rw [if_pos (Nat.blt_eq.mpr hi5), dif_pos hi5]
    have hc := hcut ⟨i, hi⟩
    simpa only [addV5Fun, dif_pos hi5] using hc
  · rw [if_neg (by simp [Nat.blt_eq]; omega), dif_neg hi5]
    have hdv : degU G U v = nz (edgeCode G w v (f 0)) + nz (edgeCode G w v (f 1)) +
        nz (edgeCode G w v (f 2)) + nz (edgeCode G w v (f 3)) + nz (edgeCode G w v (f 4)) := by
      have heq : U.filter (G.Adj v) = Vcore.filter (G.Adj v) := by
        rw [← her]; ext z; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨hz, hadj⟩ => ⟨⟨hadj.ne.symm, hz⟩, hadj⟩, fun ⟨⟨_, hz⟩, hadj⟩ => ⟨hz, hadj⟩⟩
      unfold degU; rw [heq]; exact core5_deg_sum hcore.2.1 hcore.2.2.1
    have hm_le : ∀ j : Fin 5, mCut5 degK23p (edgeCode G w v (f 0)) (edgeCode G w v (f 1))
        (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) (edgeCode G w v (f 4)) j.val ≤ defM G U v := by
      intro j
      have h1 := hcut ⟨j.val, by omega⟩
      simp only [addV5Fun, dif_pos j.isLt] at h1
      exact h1.trans (hmax (f j) (mem_of_mem_erase (hsub (isCore_mem hcore j))))
    have h0 : mCut5 degK23p (edgeCode G w v (f 0)) (edgeCode G w v (f 1)) (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) (edgeCode G w v (f 4)) 0 ≤ defM G U v := hm_le 0
    have h1 : mCut5 degK23p (edgeCode G w v (f 0)) (edgeCode G w v (f 1)) (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) (edgeCode G w v (f 4)) 1 ≤ defM G U v := hm_le 1
    have h2 : mCut5 degK23p (edgeCode G w v (f 0)) (edgeCode G w v (f 1)) (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) (edgeCode G w v (f 4)) 2 ≤ defM G U v := hm_le 2
    have h3 : mCut5 degK23p (edgeCode G w v (f 0)) (edgeCode G w v (f 1)) (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) (edgeCode G w v (f 4)) 3 ≤ defM G U v := hm_le 3
    have h4 : mCut5 degK23p (edgeCode G w v (f 0)) (edgeCode G w v (f 1)) (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) (edgeCode G w v (f 4)) 4 ≤ defM G U v := hm_le 4
    have hself : 4 - (nz (edgeCode G w v (f 0)) + nz (edgeCode G w v (f 1)) +
        nz (edgeCode G w v (f 2)) + nz (edgeCode G w v (f 3)) + nz (edgeCode G w v (f 4))) ≤ defM G U v := by
      unfold defM; rw [hdv]
    omega

private lemma mk_pendant_single {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {ck : CoreKind} {Vcore U : Finset (Fin n)} {f : Fin ck.size → Fin n} {v : Fin n}
    (hcore : IsCore G w c ck Vcore f) (hv : v ∈ U) (her : U.erase v = Vcore)
    (honly : ∀ u ∈ Vcore, G.Adj v u ↔ u = f ck.rootIdx) :
    ConfigCorePendant G w U := by
  have hvnot : v ∉ Vcore := her ▸ notMem_erase v U
  have hUeq : U = Vcore ∪ ([v] : List (Fin n)).toFinset := by
    ext z; simp only [mem_union, List.mem_toFinset, List.mem_singleton]
    constructor
    · intro hz
      by_cases hzv : z = v
      · exact Or.inr hzv
      · exact Or.inl (her ▸ mem_erase.mpr ⟨hzv, hz⟩)
    · rintro (hzV | rfl)
      · exact mem_of_mem_erase (her ▸ hzV)
      · exact hv
  refine ⟨c, ck, Vcore, f, [v], hcore, List.nodup_singleton v,
    fun z hz => (List.mem_singleton.mp hz) ▸ hvnot, hUeq, ?_⟩
  intro x hx y hy hnot
  have hmem : ∀ z ∈ U, z ∉ Vcore → z = v := fun z hz hzn => by
    by_contra hzv; exact hzn (her ▸ mem_erase.mpr ⟨hzv, hz⟩)
  have hvr : v ≠ f ck.rootIdx := fun h => hvnot (h ▸ isCore_mem hcore _)
  rcases hnot with hxn | hyn
  · have hxv : x = v := hmem x hx hxn
    rw [hxv]
    by_cases hyv : y ∈ Vcore
    · rw [honly y hyv]
      constructor
      · intro h; rw [h]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩ | h)
        · exact (hvr h1).elim
        · exact h2
        · exact h.elim
    · have hyv' : y = v := hmem y hy hyv
      rw [hyv']
      constructor
      · intro h; exact (G.ne_of_adj h rfl).elim
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩ | h)
        · exact (hvr h1).elim
        · exact (hvr h2).elim
        · exact h.elim
  · have hyv : y = v := hmem y hy hyn
    rw [hyv]
    by_cases hxv : x ∈ Vcore
    · rw [G.adj_comm, honly x hxv]
      constructor
      · intro h; rw [h]; exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩ | h)
        · exact h1
        · exact (hvr h2).elim
        · exact h.elim
    · have hxv' : x = v := hmem x hx hxv
      rw [hxv']
      constructor
      · intro h; exact (G.ne_of_adj h rfl).elim
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩ | h)
        · exact (hvr h1).elim
        · exact (hvr h2).elim
        · exact h.elim

private lemma close_L0_sin_one {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {ck : CoreKind} {Vcore U : Finset (Fin n)} {f : Fin ck.size → Fin n} {v : Fin n}
    (hno : NoZeroCycle G w) (hcore : IsCore G w 1 ck Vcore f)
    (hv : v ∈ U) (her : U.erase v = Vcore)
    (hmax : ∀ u ∈ U, defM G U u ≤ defM G U v)
    (hex : ∃ u ∈ Vcore, G.Adj v u) :
    FiveState G w U (defM G U) := by
  have hvnot : v ∉ Vcore := her ▸ notMem_erase v U
  have hVsub : Vcore ⊆ U := her ▸ erase_subset v U
  cases ck with
  | diamond =>
    let p0 := edgeCode G w v (f 0); let p1 := edgeCode G w v (f 1)
    let p2 := edgeCode G w v (f 2); let p3 := edgeCode G w v (f 3)
    have hchk := all4_true (all4_true (all4_true (all4_true grpChk0.2.2.2.1 (edgeCode_lt4 G w v (f 0)))
      (edgeCode_lt4 G w v (f 1))) (edgeCode_lt4 G w v (f 2))) (edgeCode_lt4 G w v (f 3))
    have hanz : any4nz p0 p1 p2 p3 = true := any4nz_of_exists hcore.2.2.1 hex
    dsimp only [p0, p1, p2, p3] at hanz
    rw [hanz] at hchk; simp only [Bool.not_true, Bool.false_or] at hchk
    by_cases hskip1 : (Nat.beq (nz p0 + nz p1 + nz p2 + nz p3) 1 && (!Nat.beq p0 0 || !Nat.beq p1 0)) = true
    · right
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', nat_beq_true, nat_beq_false] at hskip1
      obtain ⟨hsum1, hp0ne | hp1ne⟩ := hskip1
      · have hnz0 : nz p0 = 1 := by unfold nz; rw [if_neg (fun h => hp0ne (nat_beq_true.mp h))]
        have hnz1 : nz p1 = 0 := by omega
        have hnz2 : nz p2 = 0 := by omega
        have hnz3 : nz p3 = 0 := by omega
        refine mk_pendant_single hcore hv her (fun u hu => ?_)
        rw [hcore.2.2.1, mem_image] at hu; obtain ⟨i, _, rfl⟩ := hu
        fin_cases i
        · simp [(edgeCode_ne_zero hp0ne).1, CoreKind.rootIdx]
        · have hna : ¬ G.Adj v (f 1) := by intro h; simp [p1, nz_edgeCode, h] at hnz1
          exact iff_of_false hna (fun h => by have := congrArg Fin.val (hcore.2.1 h); simp [CoreKind.rootIdx] at this)
        · have hna : ¬ G.Adj v (f 2) := by intro h; simp [p2, nz_edgeCode, h] at hnz2
          exact iff_of_false hna (fun h => by have := congrArg Fin.val (hcore.2.1 h); simp [CoreKind.rootIdx] at this)
        · have hna : ¬ G.Adj v (f 3) := by intro h; simp [p3, nz_edgeCode, h] at hnz3
          exact iff_of_false hna (fun h => by have := congrArg Fin.val (hcore.2.1 h); simp [CoreKind.rootIdx] at this)
      · have hnz1 : nz p1 = 1 := by unfold nz; rw [if_neg (fun h => hp1ne (nat_beq_true.mp h))]
        have hnz0 : nz p0 = 0 := by omega
        have hnz2 : nz p2 = 0 := by omega
        have hnz3 : nz p3 = 0 := by omega
        let sw : Fin 4 → Fin 4 := fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3
        have hsw_inv : ∀ i : Fin 4, sw (sw i) = i := by decide
        have hsw_adj : ∀ i j : Fin 4, adjDiamond 1 (sw i).val (sw j).val = adjDiamond 1 i.val j.val := by decide
        let f' : Fin 4 → Fin n := fun i => f (sw i)
        have hcore' : IsCore G w 1 .diamond Vcore f' := by
          refine ⟨hcore.1, fun a b h => by have := hcore.2.1 h; rw [← hsw_inv a, ← hsw_inv b, this], ?_, ?_⟩
          · rw [hcore.2.2.1]; ext z; simp only [mem_image, mem_univ, true_and]
            exact ⟨fun ⟨j, hj⟩ => ⟨sw j, by simp [f', hsw_inv, hj]⟩, fun ⟨j, hj⟩ => ⟨sw j, hj⟩⟩
          · intro i j
            have hs := hcore.2.2.2 (sw i) (sw j)
            simp only [CoreKind.adj, hsw_adj] at hs ⊢
            exact hs
        refine mk_pendant_single hcore' hv her (fun u hu => ?_)
        rw [hcore.2.2.1, mem_image] at hu; obtain ⟨i, _, rfl⟩ := hu
        fin_cases i
        · have hna : ¬ G.Adj v (f 0) := by intro h; simp [p0, nz_edgeCode, h] at hnz0
          exact iff_of_false hna (fun h => by have := congrArg Fin.val (hcore.2.1 h); simp [sw, CoreKind.rootIdx] at this)
        · simp [(edgeCode_ne_zero hp1ne).1, f', sw, CoreKind.rootIdx]
        · have hna : ¬ G.Adj v (f 2) := by intro h; simp [p2, nz_edgeCode, h] at hnz2
          exact iff_of_false hna (fun h => by have := congrArg Fin.val (hcore.2.1 h); simp [sw, CoreKind.rootIdx] at this)
        · have hna : ¬ G.Adj v (f 3) := by intro h; simp [p3, nz_edgeCode, h] at hnz3
          exact iff_of_false hna (fun h => by have := congrArg Fin.val (hcore.2.1 h); simp [sw, CoreKind.rootIdx] at this)
    · by_cases hskip2 : (Nat.beq p0 1 && Nat.beq p1 1 && Nat.beq p2 0 && Nat.beq p3 0) = true
      · right
        simp only [Bool.and_eq_true, nat_beq_true] at hskip2
        obtain ⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩ := hskip2
        have hv0 : G.Adj v (f 0) ∧ w s(v, f 0) = 0 := by
          have := edgeCode_ne_zero (by omega : p0 ≠ 0); simpa [p0, hp0] using this
        have hv1 : G.Adj v (f 1) ∧ w s(v, f 1) = 0 := by
          have := edgeCode_ne_zero (by omega : p1 ≠ 0); simpa [p1, hp1] using this
        have hv2 : ¬ G.Adj v (f 2) := (edgeCode_eq_zero_iff G w v (f 2)).mp hp2
        have hv3 : ¬ G.Adj v (f 3) := (edgeCode_eq_zero_iff G w v (f 3)).mp hp3
        let f' : Fin 5 → Fin n := fun i => match i.val with | 0 => v | 1 => f 0 | 2 => f 1 | 3 => f 2 | _ => f 3
        have hf'_inj : Function.Injective f' := by
          intro a b heq
          fin_cases a <;> fin_cases b <;> simp only [f'] at heq
          all_goals first
            | rfl
            | exact (hvnot (heq ▸ isCore_mem hcore _)).elim
            | exact (hvnot (heq.symm ▸ isCore_mem hcore _)).elim
            | exact (by have := hcore.2.1 heq; revert this; decide)
        have hU_img : U = Finset.univ.image f' := by
          ext z; simp only [mem_image, mem_univ, true_and]
          constructor
          · intro hz
            by_cases hzv : z = v
            · exact ⟨0, hzv.symm⟩
            · have hzV : z ∈ Vcore := her ▸ mem_erase.mpr ⟨hzv, hz⟩
              rw [hcore.2.2.1, mem_image] at hzV; obtain ⟨i, _, rfl⟩ := hzV
              fin_cases i
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩
              · exact ⟨4, rfl⟩
          · rintro ⟨i, rfl⟩
            fin_cases i <;> simp only [f']
            · exact hv
            · exact hVsub (isCore_mem hcore 0)
            · exact hVsub (isCore_mem hcore 1)
            · exact hVsub (isCore_mem hcore 2)
            · exact hVsub (isCore_mem hcore 3)
        have hrel : ∀ (a b : Fin 4), adjK23p (a.val + 1) (b.val + 1) = adjDiamond 1 a.val b.val := by decide
        have hf'_succ : ∀ (i : Fin 5) (h : i.val ≠ 0), f' i = f ⟨i.val - 1, by change i.val - 1 < 4; omega⟩ := by
          intro i h; fin_cases i
          · exact (h rfl).elim
          · rfl
          · rfl
          · rfl
          · rfl
        have hcore' : IsCore G w 1 .k23p U f' := by
          refine ⟨by decide, hf'_inj, hU_img, fun i j => ?_⟩
          by_cases hi : i.val = 0
          · have hi0 : i = 0 := Fin.ext hi
            subst hi0
            fin_cases j <;> simp only [CoreKind.adj]
            · exact ⟨iff_of_false (G.loopless.irrefl _) (by decide), fun h => absurd h (by decide)⟩
            · exact ⟨iff_of_true hv0.1 (by decide), fun _ => by change w s(v, f 0) = _; rw [hv0.2]; rfl⟩
            · exact ⟨iff_of_true hv1.1 (by decide), fun _ => by change w s(v, f 1) = _; rw [hv1.2]; rfl⟩
            · exact ⟨iff_of_false hv2 (by decide), fun h => absurd h (by decide)⟩
            · exact ⟨iff_of_false hv3 (by decide), fun h => absurd h (by decide)⟩
          · by_cases hj : j.val = 0
            · have hj0 : j = 0 := Fin.ext hj
              subst hj0
              fin_cases i <;> simp only [CoreKind.adj]
              · exact (hi rfl).elim
              · exact ⟨iff_of_true hv0.1.symm (by decide), fun _ => by change w s(f 0, v) = _; rw [Sym2.eq_swap, hv0.2]; rfl⟩
              · exact ⟨iff_of_true hv1.1.symm (by decide), fun _ => by change w s(f 1, v) = _; rw [Sym2.eq_swap, hv1.2]; rfl⟩
              · exact ⟨iff_of_false (fun h => hv2 h.symm) (by decide), fun h => absurd h (by decide)⟩
              · exact ⟨iff_of_false (fun h => hv3 h.symm) (by decide), fun h => absurd h (by decide)⟩
            · have hi5 : i.val < 5 := i.isLt
              have hj5 : j.val < 5 := j.isLt
              let a : Fin 4 := ⟨i.val - 1, by omega⟩
              let b : Fin 4 := ⟨j.val - 1, by omega⟩
              have ha : a.val + 1 = i.val := by simp [a]; omega
              have hb : b.val + 1 = j.val := by simp [b]; omega
              have hrel' : adjK23p i.val j.val = adjDiamond 1 a.val b.val := by rw [← ha, ← hb, hrel a b]
              rw [hf'_succ i hi, hf'_succ j hj]
              have hs := hcore.2.2.2 a b
              simp only [CoreKind.adj, hrel'] at hs ⊢
              exact hs
        exact ⟨1, .k23p, U, f', [], hcore', List.nodup_nil, fun _ h => (List.not_mem_nil h).elim,
          by simp, fun _ hx _ hy hnot => by rcases hnot with h | h <;> exact (h (by assumption)).elim⟩
      · left
        have h1f : (Nat.beq (nz p0 + nz p1 + nz p2 + nz p3) 1 && (!Nat.beq p0 0 || !Nat.beq p1 0)) = false :=
          Bool.eq_false_iff.mpr hskip1
        have h2f : (Nat.beq p0 1 && Nat.beq p1 1 && Nat.beq p2 0 && Nat.beq p3 0) = false :=
          Bool.eq_false_iff.mpr hskip2
        dsimp only [p0, p1, p2, p3] at h1f h2f
        rw [h1f, h2f] at hchk; simp only [Bool.false_or] at hchk
        have R := mkAddV4Realizer rfl hcore hVsub hv hvnot
        have hm := mSin4_le rfl hcore hv her hmax
        have hwf := T4.all_get3 wf_L0_sin_diamond (it_L0_sin_diamond.get4 p0 p1 p2 p3)
        exact sound_fastCheck_close hno R hm (by omega) hwf hchk
  | k4 =>
    let p0 := edgeCode G w v (f 0); let p1 := edgeCode G w v (f 1)
    let p2 := edgeCode G w v (f 2); let p3 := edgeCode G w v (f 3)
    have hchk := all4_true (all4_true (all4_true (all4_true grpChk1.2.2.2.1 (edgeCode_lt4 G w v (f 0)))
      (edgeCode_lt4 G w v (f 1))) (edgeCode_lt4 G w v (f 2))) (edgeCode_lt4 G w v (f 3))
    have hanz : any4nz p0 p1 p2 p3 = true := any4nz_of_exists hcore.2.2.1 hex
    dsimp only [p0, p1, p2, p3] at hanz
    rw [hanz] at hchk; simp only [Bool.not_true, Bool.false_or] at hchk
    by_cases hskip : Nat.beq (nz p0 + nz p1 + nz p2 + nz p3) 1 = true
    · right
      have hsum1 : nz p0 + nz p1 + nz p2 + nz p3 = 1 := nat_beq_true.mp hskip
      obtain ⟨u0, hu0, hvu0⟩ := hex
      rw [hcore.2.2.1, mem_image] at hu0; obtain ⟨k, _, rfl⟩ := hu0
      let rot : Fin 4 → Fin 4 := fun i => ⟨(i.val + k.val) % 4, Nat.mod_lt _ (by omega)⟩
      have hrot_inj : Function.Injective rot := fun a b h => Fin.ext (by
        have h1 : (a.val + k.val) % 4 = (b.val + k.val) % 4 := congrArg Fin.val h
        omega)
      have hrot_adj_all : ∀ (k0 i j : Fin 4), adjK4 ((i.val + k0.val) % 4) ((j.val + k0.val) % 4) = adjK4 i.val j.val := by
        decide
      have hrot_adj : ∀ i j : Fin 4, adjK4 (rot i).val (rot j).val = adjK4 i.val j.val :=
        fun i j => hrot_adj_all k i j
      let f' : Fin 4 → Fin n := fun i => f (rot i)
      have hcore' : IsCore G w 1 .k4 Vcore f' := by
        refine ⟨hcore.1, fun a b h => hrot_inj (hcore.2.1 h), ?_, ?_⟩
        · rw [hcore.2.2.1]; ext z; simp only [mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨j, rfl⟩
            have hsurj : Function.Surjective rot := (Finite.injective_iff_surjective).mp hrot_inj
            obtain ⟨i, hi⟩ := hsurj j
            exact ⟨i, by simp [f', hi]⟩
          · rintro ⟨i, rfl⟩; exact ⟨rot i, rfl⟩
        · intro i j
          have hs := hcore.2.2.2 (rot i) (rot j)
          simp only [CoreKind.adj, hrot_adj] at hs ⊢
          exact hs
      have hcard1 : (Vcore.filter (G.Adj v)).card = 1 := by
        rw [core4_deg_sum hcore.2.1 hcore.2.2.1]; exact hsum1
      have hsing : Vcore.filter (G.Adj v) = {f k} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
        have hmem : f k ∈ Vcore.filter (G.Adj v) := mem_filter.mpr ⟨isCore_mem hcore k, hvu0⟩
        rw [ha, mem_singleton] at hmem; rw [ha, hmem]
      refine mk_pendant_single hcore' hv her (fun u hu => ?_)
      have hfk : f' CoreKind.k4.rootIdx = f k := by
        dsimp only [f', rot, CoreKind.rootIdx]
        congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])
      rw [hfk]
      constructor
      · intro hadj
        have : u ∈ Vcore.filter (G.Adj v) := mem_filter.mpr ⟨hu, hadj⟩
        rw [hsing, mem_singleton] at this; exact this
      · rintro rfl; exact hvu0
    · left
      have hf : Nat.beq (nz p0 + nz p1 + nz p2 + nz p3) 1 = false := Bool.eq_false_iff.mpr hskip
      dsimp only [p0, p1, p2, p3] at hf
      rw [hf] at hchk; simp only [Bool.false_or] at hchk
      have R := mkAddV4Realizer rfl hcore hVsub hv hvnot
      have hm := mSin4_le rfl hcore hv her hmax
      have hwf := T4.all_get3 wf_L0_sin_k4 (it_L0_sin_k4.get4 p0 p1 p2 p3)
      exact sound_fastCheck_close hno R hm (by omega) hwf hchk
  | k23p =>
    let p0 := edgeCode G w v (f 0); let p1 := edgeCode G w v (f 1)
    let p2 := edgeCode G w v (f 2); let p3 := edgeCode G w v (f 3); let p4 := edgeCode G w v (f 4)
    have hchk := all4_true (all4_true (all4_true (all4_true (all4_true grpChk1.1
      (edgeCode_lt4 G w v (f 0))) (edgeCode_lt4 G w v (f 1)))
      (edgeCode_lt4 G w v (f 2))) (edgeCode_lt4 G w v (f 3))) (edgeCode_lt4 G w v (f 4))
    have hanz : any5nz p0 p1 p2 p3 p4 = true := any5nz_of_exists hcore.2.2.1 hex
    dsimp only [p0, p1, p2, p3, p4] at hanz
    rw [hanz] at hchk; simp only [Bool.not_true, Bool.false_or] at hchk
    by_cases hskip : (!Nat.beq p0 0 && Nat.beq p1 0 && Nat.beq p2 0 && Nat.beq p3 0 && Nat.beq p4 0) = true
    · right
      simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_true, nat_beq_false] at hskip
      obtain ⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, hp4⟩ := hskip
      refine mk_pendant_single hcore hv her (fun u hu => ?_)
      rw [hcore.2.2.1, mem_image] at hu; obtain ⟨i, _, rfl⟩ := hu
      fin_cases i
      · simp [(edgeCode_ne_zero hp0).1, CoreKind.rootIdx]
      · exact iff_of_false ((edgeCode_eq_zero_iff G w v (f 1)).mp hp1)
          (fun h => by have := congrArg Fin.val (hcore.2.1 h); simp [CoreKind.rootIdx] at this)
      · exact iff_of_false ((edgeCode_eq_zero_iff G w v (f 2)).mp hp2)
          (fun h => by have := congrArg Fin.val (hcore.2.1 h); simp [CoreKind.rootIdx] at this)
      · exact iff_of_false ((edgeCode_eq_zero_iff G w v (f 3)).mp hp3)
          (fun h => by have := congrArg Fin.val (hcore.2.1 h); simp [CoreKind.rootIdx] at this)
      · exact iff_of_false ((edgeCode_eq_zero_iff G w v (f 4)).mp hp4)
          (fun h => by have := congrArg Fin.val (hcore.2.1 h); simp [CoreKind.rootIdx] at this)
    · left
      have hf : (!Nat.beq p0 0 && Nat.beq p1 0 && Nat.beq p2 0 && Nat.beq p3 0 && Nat.beq p4 0) = false :=
        Bool.eq_false_iff.mpr hskip
      dsimp only [p0, p1, p2, p3, p4] at hf
      rw [hf] at hchk; simp only [Bool.false_or] at hchk
      have R := mkAddV5Realizer hcore hVsub hv hvnot
      have hm := mSin5_le hcore hv her hmax
      have hwf := T4.all_get3 wf_L0_sin_k23p (it_L0_sin_k23p.get5 p0 p1 p2 p3 p4)
      exact sound_fastCheck_close hno R hm (by omega) hwf hchk

lemma close_L0_sin {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {ck : CoreKind} {Vcore U : Finset (Fin n)} {f : Fin ck.size → Fin n} {v : Fin n}
    (hno : NoZeroCycle G w) (hcore : IsCore G w c ck Vcore f)
    (hv : v ∈ U) (her : U.erase v = Vcore)
    (hmax : ∀ u ∈ U, defM G U u ≤ defM G U v)
    (hex : ∃ u ∈ Vcore, G.Adj v u) :
    FiveState G w U (defM G U) := by
  rcases isCore_to_one hcore with ⟨_, h1⟩ | ⟨_, h2⟩
  · exact close_L0_sin_one hno h1 hv her hmax hex
  · exact fiveState_neg (close_L0_sin_one (noZeroCycle_neg hno) h2 hv her hmax hex)

end CorePendantDischarges

/-! ### Section 6c: Pendant L>=1 Discharges, Cut-Split, and Leaf-Peel -/

section PendantCutLeaf

variable {n : ℕ}

private lemma corePendant_isConnSet {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {ck : CoreKind} {Vcore U : Finset (Fin n)} {f : Fin ck.size → Fin n}
    {tail : List (Fin n)}
    (hcore : IsCore G w c ck Vcore f)
    (hnd : tail.Nodup) (hdis : ∀ z ∈ tail, z ∉ Vcore)
    (hU : U = Vcore ∪ tail.toFinset)
    (hedg : ∀ x ∈ U, ∀ y ∈ U, (x ∉ Vcore ∨ y ∉ Vcore) →
      (G.Adj x y ↔ IsAdjInList x y (f ck.rootIdx :: tail))) :
    IsConnSet G U := by
  have hrV : f ck.rootIdx ∈ Vcore := isCore_mem hcore ck.rootIdx
  have hrU : f ck.rootIdx ∈ U := hU ▸ mem_union_left _ hrV
  have hreach_root : ∀ z ∈ U, ∃ p : G.Walk (f ck.rootIdx) z, InSet U p := by
    intro z hz
    rw [hU, mem_union] at hz
    rcases hz with hzV | hzT
    · rw [hcore.2.2.1, mem_image] at hzV
      obtain ⟨j, _, rfl⟩ := hzV
      by_cases hj : j = ck.rootIdx
      · subst hj; exact ⟨Walk.nil, inSet_nil hrU⟩
      · by_cases hd01 : ck = .diamond ∧ ((ck.rootIdx.val = 0 ∧ j.val = 1) ∨ (ck.rootIdx.val = 1 ∧ j.val = 0))
        · obtain ⟨rfl, h01⟩ := hd01
          have hj1 : j = 1 := Fin.ext (by
            rcases h01 with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · simp [CoreKind.rootIdx] at h)
          -- 0 -> 2 -> 1 in diamond
          have h02 : G.Adj (f 0) (f 2) := (hcore.2.2.2 0 2).1.mpr (by decide)
          have h21 : G.Adj (f 2) (f 1) := (hcore.2.2.2 2 1).1.mpr (by decide)
          rw [hj1]
          exact ⟨Walk.cons h02 (Walk.cons h21 .nil),
            inSet_cons (hU ▸ mem_union_left _ (isCore_mem hcore 0))
              (inSet_cons (hU ▸ mem_union_left _ (isCore_mem hcore 2))
                (inSet_nil (hU ▸ mem_union_left _ (isCore_mem hcore 1))))⟩
        · obtain ⟨p1, _, _, hi1, _, _, _⟩ := core_pair_twoPath hcore (Ne.symm hj) hd01
          exact ⟨p1, inSet_mono (hU ▸ subset_union_left) hi1⟩
    · have hzt := List.mem_toFinset.mp hzT
      have hnd_all : (f ck.rootIdx :: tail).Nodup :=
        List.nodup_cons.mpr ⟨fun h => hdis _ h hrV, hnd⟩
      obtain ⟨p_all, _, hi_all, hsup⟩ := isAdjInList_walk (f ck.rootIdx) tail hnd_all
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact hrU
          · exact hU ▸ mem_union_right _ (List.mem_toFinset.mpr hxt))
        (fun x y hxy => by
          have ⟨hx, hy⟩ := isAdjInList_mem hxy
          have hxU : x ∈ U := by
            rcases List.mem_cons.mp hx with rfl | hxt
            · exact hrU
            · exact hU ▸ mem_union_right _ (List.mem_toFinset.mpr hxt)
          have hyU : y ∈ U := by
            rcases List.mem_cons.mp hy with rfl | hyt
            · exact hrU
            · exact hU ▸ mem_union_right _ (List.mem_toFinset.mpr hyt)
          have hnot : x ∉ Vcore ∨ y ∉ Vcore := by
            rcases List.mem_cons.mp hx with rfl | hxt
            · rcases List.mem_cons.mp hy with rfl | hyt
              · exfalso
                cases tail with
                | nil => exact hxy
                | cons b rest =>
                  have := (isAdjInList_head_neighbors hnd_all (f ck.rootIdx)).mp hxy
                  exact (List.nodup_cons.mp hnd_all).1 (by simp [this])
              · exact Or.inr (hdis y hyt)
            · exact Or.inl (hdis x hxt)
          exact (hedg x hxU y hyU hnot).mpr hxy)
      have hz_sup : z ∈ p_all.support := by rw [hsup]; exact List.mem_cons_of_mem _ hzt
      exact ⟨p_all.takeUntil z hz_sup, fun w hw => hi_all w (Walk.support_takeUntil_subset_support p_all hz_sup hw)⟩
  refine ⟨⟨f ck.rootIdx, hrU⟩, fun x hx y hy => ?_⟩
  obtain ⟨px, hpx⟩ := hreach_root x hx
  obtain ⟨py, hpy⟩ := hreach_root y hy
  exact exists_isPath_of_inSet (px.reverse.append py) (inSet_append (inSet_reverse hpx) hpy)

private lemma list_split_last {α : Type} :
    ∀ (L : List α), L ≠ [] → ∃ pre a, L = pre ++ [a]
  | [], h => (h rfl).elim
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ =>
    let ⟨pre, last, heq⟩ := list_split_last (b :: rest) (List.cons_ne_nil _ _)
    ⟨a :: pre, last, by simp [heq]⟩

private lemma list_split_last2 {α : Type} (L : List α) (hne : L ≠ []) :
    (∃ p1, L = [p1]) ∨ ∃ pref p' pL, L = pref ++ [p', pL] := by
  obtain ⟨pre, pL, rfl⟩ := list_split_last L hne
  cases pre with
  | nil => exact Or.inl ⟨pL, rfl⟩
  | cons a rest =>
    obtain ⟨pref, p', heq⟩ := list_split_last (a :: rest) (List.cons_ne_nil _ _)
    exact Or.inr ⟨pref, p', pL, by simp [heq]⟩

private lemma isAdjInList_last_eq {α : Type} {pre : List α} {a b : α}
    (hnd : (pre ++ [a, b]).Nodup) (y : α) :
    IsAdjInList b y (pre ++ [a, b]) ↔ y = a := by
  have h1 : ∀ (L : List α), (L ++ [a, b]).Nodup → (IsAdjInList b y (L ++ [a, b]) ↔ y = a) := by
    intro L
    induction L with
    | nil =>
      intro hnd'
      have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd').1 (by simp [h])
      change IsAdjInList b y [a, b] ↔ y = a
      constructor
      · rintro (⟨h, _⟩ | ⟨_, rfl⟩ | h)
        · exact (hab h.symm).elim
        · rfl
        · exact h.elim
      · intro hy; rw [hy]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | cons c rest ih =>
      intro hnd'
      have hc := List.nodup_cons.mp hnd'
      have hbc : b ≠ c := fun h => hc.1 (by simp [h])
      cases rest with
      | nil =>
        have hab : a ≠ b := fun h => (List.nodup_cons.mp hc.2).1 (by simp [h])
        change IsAdjInList b y [c, a, b] ↔ y = a
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | h)
          · exact (hbc h).elim
          · exact (hab h.symm).elim
          · exact (hab h.symm).elim
          · rfl
          · exact h.elim
        · intro hy; rw [hy]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      | cons d rest' =>
        have hbd : b ≠ d := fun h => (List.nodup_cons.mp hc.2).1 (by simp [h])
        have ih' := ih hc.2
        change IsAdjInList b y (c :: d :: (rest' ++ [a, b])) ↔ y = a
        change IsAdjInList b y (d :: (rest' ++ [a, b])) ↔ y = a at ih'
        rw [← ih']
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | h)
          · exact (hbc h).elim
          · exact (hbd h).elim
          · exact h
        · exact fun h => Or.inr (Or.inr h)
  exact h1 pre hnd

private lemma isAdjInList_penult_eq {α : Type} {pre : List α} {x a b : α}
    (hnd : (pre ++ [x, a, b]).Nodup) (y : α) :
    IsAdjInList a y (pre ++ [x, a, b]) ↔ y = x ∨ y = b := by
  have h1 : ∀ (L : List α), (L ++ [x, a, b]).Nodup → (IsAdjInList a y (L ++ [x, a, b]) ↔ y = x ∨ y = b) := by
    intro L
    induction L with
    | nil =>
      intro hnd'
      have hx := List.nodup_cons.mp hnd'
      have ha := List.nodup_cons.mp hx.2
      have hax : a ≠ x := fun h => hx.1 (by simp [h])
      have hab : a ≠ b := fun h => ha.1 (by simp [h])
      change IsAdjInList a y [x, a, b] ↔ y = x ∨ y = b
      constructor
      · rintro (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | h)
        · exact (hax h).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hab h).elim
        · exact h.elim
      · intro hy; rcases hy with hy | hy
        · rw [hy]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · rw [hy]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | cons c rest ih =>
      intro hnd'
      have hc := List.nodup_cons.mp hnd'
      have hac : a ≠ c := fun h => hc.1 (by simp [h])
      cases rest with
      | nil =>
        have hx := List.nodup_cons.mp hc.2
        have ha := List.nodup_cons.mp hx.2
        have hax : a ≠ x := fun h => hx.1 (by simp [h])
        have hab : a ≠ b := fun h => ha.1 (by simp [h])
        change IsAdjInList a y [c, x, a, b] ↔ y = x ∨ y = b
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | h)
          · exact (hac h).elim
          · exact (hax h).elim
          · exact (hax h).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hab h).elim
          · exact h.elim
        · intro hy; rcases hy with hy | hy
          · rw [hy]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · rw [hy]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      | cons d rest' =>
        have had : a ≠ d := fun h => (List.nodup_cons.mp hc.2).1 (by simp [h])
        have ih' := ih hc.2
        change IsAdjInList a y (c :: d :: (rest' ++ [x, a, b])) ↔ y = x ∨ y = b
        change IsAdjInList a y (d :: (rest' ++ [x, a, b])) ↔ y = x ∨ y = b at ih'
        rw [← ih']
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | h)
          · exact (hac h).elim
          · exact (had h).elim
          · exact h
        · exact fun h => Or.inr (Or.inr h)
  exact h1 pre hnd

private lemma corePendant_tail_walk {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {ck : CoreKind} {Vcore C : Finset (Fin n)} {f : Fin ck.size → Fin n}
    {tail : List (Fin n)}
    (hcore : IsCore G w c ck Vcore f) (hnd : tail.Nodup) (hdis : ∀ z ∈ tail, z ∉ Vcore)
    (hC : C = Vcore ∪ tail.toFinset)
    (hedg : ∀ x ∈ C, ∀ y ∈ C, (x ∉ Vcore ∨ y ∉ Vcore) →
      (G.Adj x y ↔ IsAdjInList x y (f ck.rootIdx :: tail))) :
    ∀ {pref : List (Fin n)} {x : Fin n}, (f ck.rootIdx :: tail = (f ck.rootIdx :: pref) ++ [x] ∨
      ∃ suff, f ck.rootIdx :: tail = (f ck.rootIdx :: pref) ++ x :: suff) →
      ∃ p : G.Walk (f ck.rootIdx) x, p.IsPath ∧ InSet C p ∧ p.support = f ck.rootIdx :: pref ++ [x] := by
  intro pref x hpre
  have hnd_all : (f ck.rootIdx :: tail).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hdis _ h (isCore_mem hcore ck.rootIdx), hnd⟩
  have hrC : f ck.rootIdx ∈ C := hC ▸ mem_union_left _ (isCore_mem hcore ck.rootIdx)
  have hsub_list : ∀ z ∈ f ck.rootIdx :: pref ++ [x], z ∈ f ck.rootIdx :: tail := by
    intro z hz
    rcases hpre with heq | ⟨suff, heq⟩
    · rw [heq]; exact hz
    · rw [heq]
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hz ⊢
      tauto
  have hnd_pre : (f ck.rootIdx :: pref ++ [x]).Nodup := by
    rcases hpre with heq | ⟨suff, heq⟩
    · rw [← heq]; exact hnd_all
    · rw [heq] at hnd_all
      have : (f ck.rootIdx :: pref) ++ x :: suff = (f ck.rootIdx :: pref ++ [x]) ++ suff := by simp
      rw [this] at hnd_all
      exact (List.nodup_append.mp hnd_all).1
  have hadj_pre : ∀ a b, IsAdjInList a b (f ck.rootIdx :: pref ++ [x]) → G.Adj a b := by
    intro a b hab
    have hfull : IsAdjInList a b (f ck.rootIdx :: tail) := by
      rcases hpre with heq | ⟨suff, heq⟩
      · rw [heq]; exact hab
      · rw [heq, isAdjInList_append_iff]; exact Or.inl hab
    have ⟨ha, hb⟩ := isAdjInList_mem hfull
    have haC : a ∈ C := by
      rcases List.mem_cons.mp ha with rfl | h'
      · exact hrC
      · exact hC ▸ mem_union_right _ (List.mem_toFinset.mpr h')
    have hbC : b ∈ C := by
      rcases List.mem_cons.mp hb with rfl | h'
      · exact hrC
      · exact hC ▸ mem_union_right _ (List.mem_toFinset.mpr h')
    have hnot : a ∉ Vcore ∨ b ∉ Vcore := by
      rcases List.mem_cons.mp ha with rfl | h'
      · rcases List.mem_cons.mp hb with rfl | h''
        · exfalso
          cases tail with
          | nil => exact hfull
          | cons t1 rest =>
            have := (isAdjInList_head_neighbors hnd_all (f ck.rootIdx)).mp hfull
            exact (List.nodup_cons.mp hnd_all).1 (by simp [this])
        · exact Or.inr (hdis b h'')
      · exact Or.inl (hdis a h')
    exact (hedg a haC b hbC hnot).mpr hfull
  obtain ⟨p, hp, hip, hsup⟩ := isAdjInList_walk (f ck.rootIdx) (pref ++ [x]) hnd_pre
    (fun z hz => by
      rcases List.mem_cons.mp (hsub_list z hz) with rfl | hzt
      · exact hrC
      · exact hC ▸ mem_union_right _ (List.mem_toFinset.mpr hzt))
    hadj_pre
  have hgl : (f ck.rootIdx :: (pref ++ [x])).getLast (List.cons_ne_nil _ _) = x := by
    change ((f ck.rootIdx :: pref) ++ [x]).getLast _ = x
    exact List.getLast_append_singleton (l := f ck.rootIdx :: pref)
  refine ⟨p.copy rfl hgl, (Walk.isPath_def _).mpr (by rw [Walk.support_copy]; exact hp.support_nodup),
    fun z hz => hip z (by rwa [Walk.support_copy] at hz), ?_⟩
  simpa [Walk.support_copy] using hsup

private lemma corePendant_degU_last {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {ck : CoreKind} {Vcore C : Finset (Fin n)} {f : Fin ck.size → Fin n}
    {pre : List (Fin n)} {pL : Fin n}
    (hcore : IsCore G w c ck Vcore f)
    (hnd : (pre ++ [pL]).Nodup) (hdis : ∀ z ∈ pre ++ [pL], z ∉ Vcore)
    (hC : C = Vcore ∪ (pre ++ [pL]).toFinset)
    (hedg : ∀ x ∈ C, ∀ y ∈ C, (x ∉ Vcore ∨ y ∉ Vcore) →
      (G.Adj x y ↔ IsAdjInList x y (f ck.rootIdx :: (pre ++ [pL])))) :
    degU G C pL = 1 := by
  have hpL_t : pL ∈ pre ++ [pL] := by simp
  have hpL_not : pL ∉ Vcore := hdis pL hpL_t
  have hpL_C : pL ∈ C := hC ▸ mem_union_right _ (List.mem_toFinset.mpr hpL_t)
  have hnd_all : (f ck.rootIdx :: (pre ++ [pL])).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hdis _ h (isCore_mem hcore ck.rootIdx), hnd⟩
  obtain ⟨pre0, prev, hpre0⟩ := list_split_last (f ck.rootIdx :: pre) (List.cons_ne_nil _ _)
  have hlist : f ck.rootIdx :: (pre ++ [pL]) = pre0 ++ [prev, pL] := by
    calc f ck.rootIdx :: (pre ++ [pL]) = (f ck.rootIdx :: pre) ++ [pL] := rfl
      _ = (pre0 ++ [prev]) ++ [pL] := by rw [hpre0]
      _ = pre0 ++ [prev, pL] := by simp
  have hprev_C : prev ∈ C := by
    have hmem : prev ∈ f ck.rootIdx :: pre := by rw [hpre0]; simp
    rcases List.mem_cons.mp hmem with rfl | h'
    · exact hC ▸ mem_union_left _ (isCore_mem hcore ck.rootIdx)
    · exact hC ▸ mem_union_right _ (List.mem_toFinset.mpr (by simp [h']))
  have hsing : C.filter (G.Adj pL) = {prev} := by
    ext y
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hyC, hadj⟩
      have hyl := (hedg pL hpL_C y hyC (Or.inl hpL_not)).mp hadj
      rw [hlist] at hyl hnd_all
      exact (isAdjInList_last_eq hnd_all y).mp hyl
    · intro hy; rw [hy]
      refine ⟨hprev_C, (hedg pL hpL_C prev hprev_C (Or.inl hpL_not)).mpr ?_⟩
      rw [hlist] at hnd_all ⊢
      exact (isAdjInList_last_eq hnd_all prev).mpr rfl
  unfold degU; rw [hsing, card_singleton]

private lemma corePendant_degU_penult {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {ck : CoreKind} {Vcore C : Finset (Fin n)} {f : Fin ck.size → Fin n}
    {pref : List (Fin n)} {p' pL : Fin n}
    (hcore : IsCore G w c ck Vcore f)
    (hnd : (pref ++ [p', pL]).Nodup) (hdis : ∀ z ∈ pref ++ [p', pL], z ∉ Vcore)
    (hC : C = Vcore ∪ (pref ++ [p', pL]).toFinset)
    (hedg : ∀ x ∈ C, ∀ y ∈ C, (x ∉ Vcore ∨ y ∉ Vcore) →
      (G.Adj x y ↔ IsAdjInList x y (f ck.rootIdx :: (pref ++ [p', pL])))) :
    degU G C p' = 2 := by
  have hp'_t : p' ∈ pref ++ [p', pL] := by simp
  have hpL_t : pL ∈ pref ++ [p', pL] := by simp
  have hp'_not : p' ∉ Vcore := hdis p' hp'_t
  have hp'_C : p' ∈ C := hC ▸ mem_union_right _ (List.mem_toFinset.mpr hp'_t)
  have hpL_C : pL ∈ C := hC ▸ mem_union_right _ (List.mem_toFinset.mpr hpL_t)
  have hnd_all : (f ck.rootIdx :: (pref ++ [p', pL])).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hdis _ h (isCore_mem hcore ck.rootIdx), hnd⟩
  obtain ⟨pre0, prev, hpre0⟩ := list_split_last (f ck.rootIdx :: pref) (List.cons_ne_nil _ _)
  have hlist : f ck.rootIdx :: (pref ++ [p', pL]) = pre0 ++ [prev, p', pL] := by
    calc f ck.rootIdx :: (pref ++ [p', pL]) = (f ck.rootIdx :: pref) ++ [p', pL] := rfl
      _ = (pre0 ++ [prev]) ++ [p', pL] := by rw [hpre0]
      _ = pre0 ++ [prev, p', pL] := by simp
  have hprev_C : prev ∈ C := by
    have hmem : prev ∈ f ck.rootIdx :: pref := by rw [hpre0]; simp
    rcases List.mem_cons.mp hmem with rfl | h'
    · exact hC ▸ mem_union_left _ (isCore_mem hcore ck.rootIdx)
    · exact hC ▸ mem_union_right _ (List.mem_toFinset.mpr (by simp [h']))
  have hprev_ne_pL : prev ≠ pL := by
    rw [hlist] at hnd_all
    have hsub := (List.nodup_append.mp hnd_all).2.1
    exact fun h => (List.nodup_cons.mp hsub).1 (by simp [h])
  have hpair : C.filter (G.Adj p') = {prev, pL} := by
    ext y
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hyC, hadj⟩
      have hyl := (hedg p' hp'_C y hyC (Or.inl hp'_not)).mp hadj
      rw [hlist] at hyl hnd_all
      exact (isAdjInList_penult_eq hnd_all y).mp hyl
    · intro hy; rcases hy with hy | hy
      · rw [hy]
        refine ⟨hprev_C, (hedg p' hp'_C prev hprev_C (Or.inl hp'_not)).mpr ?_⟩
        rw [hlist] at hnd_all ⊢; exact (isAdjInList_penult_eq hnd_all prev).mpr (Or.inl rfl)
      · rw [hy]
        refine ⟨hpL_C, (hedg p' hp'_C pL hpL_C (Or.inl hp'_not)).mpr ?_⟩
        rw [hlist] at hnd_all ⊢; exact (isAdjInList_penult_eq hnd_all pL).mpr (Or.inr rfl)
  unfold degU; rw [hpair, card_pair hprev_ne_pL]

-- Helper for mPend4/5 bounds when tail != []
private lemma mPend4_le {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {ck : CoreKind} (hsz : ck.size = 4) {Vcore C U : Finset (Fin n)}
    {f : Fin ck.size → Fin n} {tail : List (Fin n)} {v : Fin n} {mv : Nat}
    (hcore : IsCore G w 1 ck Vcore f) (hne : tail ≠ [])
    (hnd : tail.Nodup) (hdis : ∀ z ∈ tail, z ∉ Vcore) (hC : C = Vcore ∪ tail.toFinset)
    (hedg : ∀ x ∈ C, ∀ y ∈ C, (x ∉ Vcore ∨ y ∉ Vcore) →
      (G.Adj x y ↔ IsAdjInList x y (f ck.rootIdx :: tail)))
    (hv : v ∈ U) (hsub : C ⊆ U.erase v)
    (hno_out : ∀ a ∈ C, ∀ b ∈ U.erase v, b ∉ C → ¬ G.Adj a b)
    (hmv : mv ≤ defM G U v) :
    let f4 : Fin 4 → Fin n := fun i => f (i.cast hsz.symm)
    ∀ i : Fin 5, mPend4 ck.deg (edgeCode G w v (f4 0)) (edgeCode G w v (f4 1))
      (edgeCode G w v (f4 2)) (edgeCode G w v (f4 3)) mv i.val ≤ defM G U (addV4Fun f4 v i) := by
  intro f4 ⟨i, hi⟩
  simp only [mPend4, addV4Fun]
  by_cases hi4 : i < 4
  · rw [if_pos (Nat.blt_eq.mpr hi4), dif_pos hi4]
    have hget : patGet4 (edgeCode G w v (f4 0)) (edgeCode G w v (f4 1))
        (edgeCode G w v (f4 2)) (edgeCode G w v (f4 3)) i = edgeCode G w v (f4 ⟨i, hi4⟩) := by
      rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
    rw [hget, nz_edgeCode]
    let j : Fin ck.size := (⟨i, hi4⟩ : Fin 4).cast hsz.symm
    have hd := degU_comp_add hv hsub hno_out (hC ▸ mem_union_left _ (isCore_mem hcore j))
    have hc := corePendant_degU_core hcore hnd hdis hC hedg j
    have h0iff : (Nat.beq i 0 = true) ↔ (tail ≠ [] ∧ j = ck.rootIdx) := by
      rw [nat_beq_true]
      simp [hne, j, CoreKind.rootIdx, Fin.ext_iff]
    have hite : (if Nat.beq i 0 = true then 1 else 0) = if tail ≠ [] ∧ j = ck.rootIdx then 1 else 0 := by
      by_cases h : Nat.beq i 0 = true
      · rw [if_pos h, if_pos (h0iff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (h0iff.mpr h'))]
    unfold defM
    change 4 - (ck.deg i + if Nat.beq i 0 = true then 1 else 0) - (if G.Adj v (f j) then 1 else 0) ≤
      4 - degU G U (f j)
    rw [hd, hc, hite]
    change 4 - (ck.deg i + if tail ≠ [] ∧ j = ck.rootIdx then 1 else 0) - (if G.Adj v (f j) then 1 else 0) ≤
      4 - (ck.deg i + (if tail ≠ [] ∧ j = ck.rootIdx then 1 else 0) + if G.Adj v (f j) then 1 else 0)
    omega
  · have hi_eq : i = 4 := by omega
    subst hi_eq
    rw [if_neg (by simp [Nat.blt_eq]), if_pos (nat_beq_true.mpr rfl), dif_neg (by omega)]
    exact hmv

private lemma mPend5_le {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {Vcore C U : Finset (Fin n)} {f : Fin 5 → Fin n} {tail : List (Fin n)} {v : Fin n} {mv : Nat}
    (hcore : IsCore G w 1 .k23p Vcore f) (hne : tail ≠ [])
    (hnd : tail.Nodup) (hdis : ∀ z ∈ tail, z ∉ Vcore) (hC : C = Vcore ∪ tail.toFinset)
    (hedg : ∀ x ∈ C, ∀ y ∈ C, (x ∉ Vcore ∨ y ∉ Vcore) →
      (G.Adj x y ↔ IsAdjInList x y (f CoreKind.k23p.rootIdx :: tail)))
    (hv : v ∈ U) (hsub : C ⊆ U.erase v)
    (hno_out : ∀ a ∈ C, ∀ b ∈ U.erase v, b ∉ C → ¬ G.Adj a b)
    (hmv : mv ≤ defM G U v) :
    ∀ i : Fin 6, mPend5 degK23p (edgeCode G w v (f 0)) (edgeCode G w v (f 1))
      (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) (edgeCode G w v (f 4)) mv i.val ≤
      defM G U (addV5Fun f v i) := by
  intro ⟨i, hi⟩
  simp only [mPend5, addV5Fun]
  by_cases hi5 : i < 5
  · rw [if_pos (Nat.blt_eq.mpr hi5), dif_pos hi5]
    have hget : patGet5 (edgeCode G w v (f 0)) (edgeCode G w v (f 1))
        (edgeCode G w v (f 2)) (edgeCode G w v (f 3)) (edgeCode G w v (f 4)) i =
        edgeCode G w v (f ⟨i, hi5⟩) := by
      rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega
    rw [hget, nz_edgeCode]
    let j : Fin 5 := ⟨i, hi5⟩
    have hd := degU_comp_add hv hsub hno_out (hC ▸ mem_union_left _ (isCore_mem hcore j))
    have hc := corePendant_degU_core hcore hnd hdis hC hedg j
    have h0iff : (Nat.beq i 0 = true) ↔ (tail ≠ [] ∧ j = CoreKind.k23p.rootIdx) := by
      rw [nat_beq_true]; simp [hne, j, CoreKind.rootIdx, Fin.ext_iff]
    have hite : (if Nat.beq i 0 = true then 1 else 0) = if tail ≠ [] ∧ j = CoreKind.k23p.rootIdx then 1 else 0 := by
      by_cases h : Nat.beq i 0 = true
      · rw [if_pos h, if_pos (h0iff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (h0iff.mpr h'))]
    unfold defM
    change 4 - (degK23p i + if Nat.beq i 0 = true then 1 else 0) - (if G.Adj v (f j) then 1 else 0) ≤
      4 - degU G U (f j)
    rw [hd, hc, hite]
    change 4 - (degK23p i + if tail ≠ [] ∧ j = CoreKind.k23p.rootIdx then 1 else 0) - (if G.Adj v (f j) then 1 else 0) ≤
      4 - (degK23p i + (if tail ≠ [] ∧ j = CoreKind.k23p.rootIdx then 1 else 0) + if G.Adj v (f j) then 1 else 0)
    omega
  · have hi_eq : i = 5 := by omega
    subst hi_eq
    rw [if_neg (by simp [Nat.blt_eq]), if_pos (nat_beq_true.mpr rfl), dif_neg (by omega)]
    exact hmv

-- 3. close_pend_cut (tail != [], cut-vertex v, min-deg >= 2 on U)
private lemma close_pend_cut_one {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {ck : CoreKind} {Vcore C U : Finset (Fin n)} {f : Fin ck.size → Fin n}
    {tail : List (Fin n)} {v : Fin n}
    (hno : NoZeroCycle G w) (hcore : IsCore G w 1 ck Vcore f) (hne : tail ≠ [])
    (hnd : tail.Nodup) (hdis : ∀ z ∈ tail, z ∉ Vcore) (hC : C = Vcore ∪ tail.toFinset)
    (hedg : ∀ x ∈ C, ∀ y ∈ C, (x ∉ Vcore ∨ y ∉ Vcore) →
      (G.Adj x y ↔ IsAdjInList x y (f ck.rootIdx :: tail)))
    (hv : v ∈ U) (hsub : C ⊆ U.erase v)
    (hno_out : ∀ a ∈ C, ∀ b ∈ U.erase v, b ∉ C → ¬ G.Adj a b)
    (hmin2 : ∀ u ∈ U, 2 ≤ degU G U u) :
    Close4 G w U (defM G U) ∨ ∃ x ∈ C, 1 ≤ defM G U x ∧ TwoPath G w (insert v C) v x := by
  obtain ⟨pre, pL, rfl⟩ := list_split_last tail hne
  have hpL_t : pL ∈ pre ++ [pL] := by simp
  have hpL_C : pL ∈ C := hC ▸ mem_union_right _ (List.mem_toFinset.mpr hpL_t)
  have hd_pL_C : degU G C pL = 1 := corePendant_degU_last hcore hnd hdis hC hedg
  have hd_pL_U := degU_comp_add hv hsub hno_out hpL_C
  have hvpL : G.Adj v pL := by
    have h2 := hmin2 pL (mem_of_mem_erase (hsub hpL_C))
    by_contra h; rw [if_neg h, add_zero, hd_pL_C] at hd_pL_U; omega
  have hmpL : 1 ≤ defM G U pL := by unfold defM; rw [if_pos hvpL, hd_pL_C] at hd_pL_U; omega
  have hsubI : insert v C ⊆ U := insert_subset hv (hsub.trans (erase_subset _ _))
  have hvnotC : v ∉ C := fun h => (notMem_erase v U) (hsub h)
  have hvnotV : v ∉ Vcore := fun h => hvnotC (hC ▸ mem_union_left _ h)
  have hVsubC : Vcore ⊆ C := hC ▸ subset_union_left
  have hVsubI : insert v Vcore ⊆ insert v C := insert_subset_insert v hVsubC
  obtain ⟨ptail, hpt_path, hpt_in, hpt_sup⟩ :=
    corePendant_tail_walk hcore hnd hdis hC hedg (pref := pre) (x := pL) (Or.inl rfl)
  by_cases hexV : ∃ u ∈ Vcore, G.Adj v u
  · have liftV : Close4 G w (insert v Vcore) (defM G U) ∨
        (∃ x ∈ insert v Vcore, x ≠ v ∧ 1 ≤ defM G U x ∧ TwoPath G w (insert v Vcore) v x) →
        Close4 G w U (defM G U) ∨ ∃ x ∈ C, 1 ≤ defM G U x ∧ TwoPath G w (insert v C) v x := by
      rintro (h4 | ⟨x, hxI, hxv, hmx, htp⟩)
      · left
        have hsubU : insert v Vcore ⊆ U := hVsubI.trans hsubI
        rcases h4 with ⟨x, hx, h⟩ | ⟨x, hx, y, hy, h1, h2, h3⟩ |
          ⟨x, hx, y, hy, h1, h2, h3, htp⟩ | ⟨x, hx, y, hy, h1, h2, h3, htp⟩
        · exact Or.inl ⟨x, hsubU hx, h⟩
        · exact Or.inr (Or.inl ⟨x, hsubU hx, y, hsubU hy, h1, h2, h3⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨x, hsubU hx, y, hsubU hy, h1, h2, h3, twoPath_mono hsubU htp⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, hsubU hx, y, hsubU hy, h1, h2, h3, threePath_mono hsubU htp⟩))
      · right
        rcases mem_insert.mp hxI with rfl | hxV
        · exact (hxv rfl).elim
        · exact ⟨x, hVsubC hxV, hmx, twoPath_mono hVsubI htp⟩
    cases ck with
    | diamond =>
      apply liftV
      let p0 := edgeCode G w v (f 0); let p1 := edgeCode G w v (f 1)
      let p2 := edgeCode G w v (f 2); let p3 := edgeCode G w v (f 3)
      have hchk := all4_true (all4_true (all4_true (all4_true grpChk3.2.1 (edgeCode_lt4 G w v (f 0)))
        (edgeCode_lt4 G w v (f 1))) (edgeCode_lt4 G w v (f 2))) (edgeCode_lt4 G w v (f 3))
      have hanz : any4nz p0 p1 p2 p3 = true := any4nz_of_exists hcore.2.2.1 hexV
      dsimp only [p0, p1, p2, p3] at hanz
      rw [hanz] at hchk; simp only [Bool.not_true, Bool.false_or] at hchk
      have R := mkAddV4Realizer rfl hcore (subset_insert v Vcore) (mem_insert_self v Vcore) hvnotV
      have hm := mPend4_le rfl hcore hne hnd hdis hC hedg hv hsub hno_out (Nat.zero_le _)
      have hwf := T4.all_get3 wf_pendBase_cut_diamond (it_pendBase_cut_diamond.get4 p0 p1 p2 p3)
      exact sound_fastCheck_cut hno R hm (by omega) hwf hchk
    | k23p =>
      apply liftV
      let p0 := edgeCode G w v (f 0); let p1 := edgeCode G w v (f 1)
      let p2 := edgeCode G w v (f 2); let p3 := edgeCode G w v (f 3); let p4 := edgeCode G w v (f 4)
      have hchk := all4_true (all4_true (all4_true (all4_true (all4_true grpChk3.1
        (edgeCode_lt4 G w v (f 0))) (edgeCode_lt4 G w v (f 1)))
        (edgeCode_lt4 G w v (f 2))) (edgeCode_lt4 G w v (f 3))) (edgeCode_lt4 G w v (f 4))
      have hanz : any5nz p0 p1 p2 p3 p4 = true := any5nz_of_exists hcore.2.2.1 hexV
      dsimp only [p0, p1, p2, p3, p4] at hanz
      rw [hanz] at hchk; simp only [Bool.not_true, Bool.false_or] at hchk
      have R := mkAddV5Realizer hcore (subset_insert v Vcore) (mem_insert_self v Vcore) hvnotV
      have hm := mPend5_le hcore hne hnd hdis hC hedg hv hsub hno_out (Nat.zero_le _)
      have hwf := T4.all_get3 wf_pendBase_cut_k23p (it_pendBase_cut_k23p.get5 p0 p1 p2 p3 p4)
      exact sound_fastCheck_cut hno R hm (by omega) hwf hchk
    | k4 =>
      let p0 := edgeCode G w v (f 0); let p1 := edgeCode G w v (f 1)
      let p2 := edgeCode G w v (f 2); let p3 := edgeCode G w v (f 3)
      have hchk := all4_true (all4_true (all4_true (all4_true grpChk3.2.2.1 (edgeCode_lt4 G w v (f 0)))
        (edgeCode_lt4 G w v (f 1))) (edgeCode_lt4 G w v (f 2))) (edgeCode_lt4 G w v (f 3))
      have hanz : any4nz p0 p1 p2 p3 = true := any4nz_of_exists hcore.2.2.1 hexV
      dsimp only [p0, p1, p2, p3] at hanz
      rw [hanz] at hchk; simp only [Bool.not_true, Bool.false_or] at hchk
      by_cases hsurv : (Nat.beq p0 0 && Nat.beq p1 2 && Nat.beq p2 1 && Nat.beq p3 2) = true
      · right
        simp only [Bool.and_eq_true, nat_beq_true] at hsurv
        obtain ⟨⟨⟨_, hp1⟩, hp2⟩, _⟩ := hsurv
        have hv1 : G.Adj v (f 1) ∧ w s(v, f 1) = 1 := by
          have := edgeCode_ne_zero (by omega : p1 ≠ 0); simpa [p1, hp1] using this
        have hv2 : G.Adj v (f 2) ∧ w s(v, f 2) = 0 := by
          have := edgeCode_ne_zero (by omega : p2 ≠ 0); simpa [p2, hp2] using this
        have h10 : G.Adj (f 1) (f 0) ∧ w s(f 1, f 0) = 1 := by
          have hs := hcore.2.2.2 1 0
          exact ⟨hs.1.mpr (by decide), by have := hs.2 (by decide); simpa [CoreKind.adj, adjK4, CoreKind.size] using this⟩
        have h20 : G.Adj (f 2) (f 0) ∧ w s(f 2, f 0) = 0 := by
          have hs := hcore.2.2.2 2 0
          exact ⟨hs.1.mpr (by decide), by have := hs.2 (by decide); simpa [CoreKind.adj, adjK4, CoreKind.size] using this⟩
        have hvne0 : v ≠ f 0 := fun h => hvnotV (h ▸ isCore_mem hcore 0)
        have htp_vr : TwoPath G w (insert v Vcore) v (f 0) := by
          refine ⟨Walk.cons hv1.1 (Walk.cons h10.1 .nil), Walk.cons hv2.1 (Walk.cons h20.1 .nil),
            ?_, ?_, ?_, ?_, ?_⟩
          · rw [Walk.isPath_def]; simp [hv1.1.ne, h10.1.ne, hvne0]
          · exact inSet_cons (mem_insert_self v Vcore)
              (inSet_cons (mem_insert_of_mem (isCore_mem hcore 1)) (inSet_nil (mem_insert_of_mem (isCore_mem hcore 0))))
          · rw [Walk.isPath_def]; simp [hv2.1.ne, h20.1.ne, hvne0]
          · exact inSet_cons (mem_insert_self v Vcore)
              (inSet_cons (mem_insert_of_mem (isCore_mem hcore 2)) (inSet_nil (mem_insert_of_mem (isCore_mem hcore 0))))
          · simp [walkWeight_cons, walkWeight_nil, hv1.2, h10.2, hv2.2, h20.2]; decide
        have hinter : ∀ z, z ∈ insert (f 0) (pre ++ [pL]).toFinset → z ∈ insert v Vcore → z = f 0 := by
          intro z hz1 hz2
          rcases mem_insert.mp hz1 with rfl | hzt
          · rfl
          · exfalso
            rcases mem_insert.mp hz2 with rfl | hzV
            · exact hvnotC (hC ▸ mem_union_right _ hzt)
            · exact hdis z (List.mem_toFinset.mp hzt) hzV
        have hpt_in' : InSet (insert (f 0) (pre ++ [pL]).toFinset) ptail := by
          intro z hz; rw [hpt_sup] at hz
          rcases List.mem_cons.mp hz with rfl | hzt
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (List.mem_toFinset.mpr hzt)
        have hTsubI : insert (f 0) (pre ++ [pL]).toFinset ⊆ insert v C :=
          insert_subset (mem_insert_of_mem (hVsubC (isCore_mem hcore 0)))
            ((hC ▸ subset_union_right).trans (subset_insert v C))
        exact ⟨pL, hpL_C, hmpL, twoPath_symm (twoPath_append_path hTsubI hVsubI hinter
          ptail.reverse hpt_path.reverse (inSet_reverse hpt_in') (twoPath_symm htp_vr))⟩
      · apply liftV
        have hf : (Nat.beq p0 0 && Nat.beq p1 2 && Nat.beq p2 1 && Nat.beq p3 2) = false :=
          Bool.eq_false_iff.mpr hsurv
        dsimp only [p0, p1, p2, p3] at hf
        rw [hf] at hchk; simp only [Bool.false_or] at hchk
        have R := mkAddV4Realizer rfl hcore (subset_insert v Vcore) (mem_insert_self v Vcore) hvnotV
        have hm := mPend4_le rfl hcore hne hnd hdis hC hedg hv hsub hno_out (Nat.zero_le _)
        have hwf := T4.all_get3 wf_pendBase_cut_k4 (it_pendBase_cut_k4.get4 p0 p1 p2 p3)
        exact sound_fastCheck_cut hno R hm (by omega) hwf hchk
  · -- v hits NO vertex of Vcore: route v - pL ~> f 0 + core_pair_twoPath (f 0) (f 2)!
    right
    let i2 : Fin ck.size := ⟨2, by cases ck <;> decide⟩
    have hi2_ne : ck.rootIdx ≠ i2 := by intro h; have := congrArg Fin.val h; simp [CoreKind.rootIdx, i2] at this
    have hnd01 : ¬ (ck = .diamond ∧ ((ck.rootIdx.val = 0 ∧ i2.val = 1) ∨ (ck.rootIdx.val = 1 ∧ i2.val = 0))) := by
      simp [CoreKind.rootIdx, i2]
    have htp_core : TwoPath G w Vcore (f ck.rootIdx) (f i2) := core_pair_twoPath hcore hi2_ne hnd01
    have hnv2 : ¬ G.Adj v (f i2) := fun h => hexV ⟨f i2, isCore_mem hcore i2, h⟩
    have hd_i2_U := degU_comp_add hv hsub hno_out (hVsubC (isCore_mem hcore i2))
    have hd_i2_C := corePendant_degU_core hcore hnd hdis hC hedg i2
    rw [if_neg hnv2, add_zero] at hd_i2_U
    rw [if_neg (by simp [hi2_ne.symm]), add_zero] at hd_i2_C
    have hmi2 : 1 ≤ defM G U (f i2) := by
      unfold defM; rw [hd_i2_U, hd_i2_C]
      have : ck.deg 2 ≤ 3 := by cases ck <;> decide
      change 1 ≤ 4 - ck.deg 2; omega
    have hv_not_pt : v ∉ ptail.reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]; exact fun h => hvnotC (hpt_in v h)
    let p_vr : G.Walk v (f ck.rootIdx) := Walk.cons hvpL ptail.reverse
    let A : Finset (Fin n) := insert v (insert (f ck.rootIdx) (pre ++ [pL]).toFinset)
    have hAsub : A ⊆ insert v C :=
      insert_subset_insert v (insert_subset (hVsubC (isCore_mem hcore ck.rootIdx)) (hC ▸ subset_union_right))
    have hVsubI' : Vcore ⊆ insert v C := hVsubC.trans (subset_insert v C)
    have hinter : ∀ z, z ∈ A → z ∈ Vcore → z = f ck.rootIdx := by
      intro z hzA hzV
      rcases mem_insert.mp hzA with rfl | hz'
      · exact (hvnotV hzV).elim
      · rcases mem_insert.mp hz' with rfl | hzt
        · rfl
        · exact (hdis z (List.mem_toFinset.mp hzt) hzV).elim
    have hip_vr : InSet A p_vr := by
      refine inSet_cons (mem_insert_self _ _) (fun z hz => ?_)
      rw [Walk.support_reverse, List.mem_reverse, hpt_sup] at hz
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (List.mem_toFinset.mpr hzt))
    exact ⟨f i2, hVsubC (isCore_mem hcore i2), hmi2,
      twoPath_append_path hAsub hVsubI' hinter p_vr (hpt_path.reverse.cons hv_not_pt) hip_vr htp_core⟩

lemma close_pend_cut {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {ck : CoreKind} {Vcore C U : Finset (Fin n)} {f : Fin ck.size → Fin n}
    {tail : List (Fin n)} {v : Fin n}
    (hno : NoZeroCycle G w) (hcore : IsCore G w c ck Vcore f) (hne : tail ≠ [])
    (hnd : tail.Nodup) (hdis : ∀ z ∈ tail, z ∉ Vcore) (hC : C = Vcore ∪ tail.toFinset)
    (hedg : ∀ x ∈ C, ∀ y ∈ C, (x ∉ Vcore ∨ y ∉ Vcore) →
      (G.Adj x y ↔ IsAdjInList x y (f ck.rootIdx :: tail)))
    (hv : v ∈ U) (hsub : C ⊆ U.erase v)
    (hno_out : ∀ a ∈ C, ∀ b ∈ U.erase v, b ∉ C → ¬ G.Adj a b)
    (hmin2 : ∀ u ∈ U, 2 ≤ degU G U u) :
    Close4 G w U (defM G U) ∨ ∃ x ∈ C, 1 ≤ defM G U x ∧ TwoPath G w (insert v C) v x := by
  rcases isCore_to_one hcore with ⟨_, h1⟩ | ⟨_, h2⟩
  · exact close_pend_cut_one hno h1 hne hnd hdis hC hedg hv hsub hno_out hmin2
  · rcases close_pend_cut_one (noZeroCycle_neg hno) h2 hne hnd hdis hC hedg hv hsub hno_out hmin2
      with h4 | ⟨x, hx, hmx, htp⟩
    · exact Or.inl (close4_neg h4)
    · exact Or.inr ⟨x, hx, hmx, twoPath_neg htp⟩

-- Cut-component upgrade: ANY component C of U \ {v} (with min-deg >= 2 on U) upgrades to Close4 or TwoPath!
lemma cut_component_upgrade {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U C : Finset (Fin n)} {v : Fin n}
    (hno : NoZeroCycle G w) (hv : v ∈ U) (hsub : C ⊆ U.erase v)
    (hno_out : ∀ a ∈ C, ∀ b ∈ U.erase v, b ∉ C → ¬ G.Adj a b)
    (hconn : IsConnSet G C) (hmin2 : ∀ u ∈ U, 2 ≤ degU G U u)
    (hex : ∃ u ∈ C, G.Adj v u)
    (h5 : FiveState G w C (defM G C)) :
    Close4 G w U (defM G U) ∨ ∃ x ∈ C, 1 ≤ defM G U x ∧ TwoPath G w (insert v C) v x := by
  rcases h5 with (hA | hB | hC2 | hC3) | ⟨c, ck, Vcore, f, tail, hcore, hnd, hdis, hC, hedg⟩
  · -- ConfigA impossible when min-deg >= 2 on U
    exfalso
    obtain ⟨x, hx, h4⟩ := hA
    have hdx := degU_comp_add hv hsub hno_out hx
    have h2 := hmin2 x (mem_of_mem_erase (hsub hx))
    unfold defM at h4; split_ifs at hdx <;> omega
  · exact lift_configB_cut hno hv hsub hno_out hconn hmin2 hB
  · exact lift_configC2_cut hv hsub hno_out hC2
  · exact lift_configC3_cut hno hv hsub hno_out hC3
  · cases tail with
    | nil =>
      have hCV : C = Vcore := by simpa using hC
      subst hCV
      exact close_L0_cut hno hcore hv hsub hno_out hex
    | cons p1 rest =>
      exact close_pend_cut hno hcore (List.cons_ne_nil _ _) hnd hdis hC hedg hv hsub hno_out hmin2

end PendantCutLeaf

/-! ### Section 6d: Virtual-Edge Contraction, Cut-Split, Leaf-Peel, and Deg-2 Non-Adjacent Discharge -/

section VirtualEdgeAndDeg2

variable {n : ℕ}

-- Cut-vertex split close (min-deg >= 2 on U, not 2-connected)
lemma cut_split_close {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)}
    (hno : NoZeroCycle G w) (hconn : IsConnSet G U) (hcard : 3 ≤ U.card)
    (hmin2 : ∀ u ∈ U, 2 ≤ degU G U u) (hnot2 : ¬ IsTwoConn G U)
    (ih : ∀ U' : Finset (Fin n), U'.card < U.card → IsConnSet G U' → FiveState G w U' (defM G U')) :
    Close4 G w U (defM G U) := by
  obtain ⟨w₀, hw₀, C₁, C₂, hC1_conn, hC2_conn, hC1_sub, hC2_sub, hdj, hC1_no, hC2_no, hex1, hex2⟩ :=
    not_isTwoConn_split hconn hcard hnot2
  have hlt1 : C₁.card < U.card :=
    (card_le_card hC1_sub).trans_lt (card_erase_lt_of_mem hw₀)
  have hlt2 : C₂.card < U.card :=
    (card_le_card hC2_sub).trans_lt (card_erase_lt_of_mem hw₀)
  rcases cut_component_upgrade hno hw₀ hC1_sub hC1_no hC1_conn hmin2 hex1 (ih C₁ hlt1 hC1_conn)
    with h4 | ⟨x₁, hx1, hm1, htp1⟩
  · exact h4
  · rcases cut_component_upgrade hno hw₀ hC2_sub hC2_no hC2_conn hmin2 hex2 (ih C₂ hlt2 hC2_conn)
      with h4 | ⟨x₂, hx2, hm2, htp2⟩
    · exact h4
    · exact Or.inr (Or.inr (Or.inr (cut_glue_C3 hw₀ hC1_sub hC2_sub hdj hx1 hx2 hm1 hm2 htp1 htp2)))

-- Leaf-peel close (exists v in U with degU G U v <= 1, card U >= 2)
lemma leaf_peel_close {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {v : Fin n}
    (hno : NoZeroCycle G w) (hconn : IsConnSet G U)
    (hv : v ∈ U) (hdv : degU G U v ≤ 1)
    (ih : ∀ U' : Finset (Fin n), U'.card < U.card → IsConnSet G U' → FiveState G w U' (defM G U')) :
    FiveState G w U (defM G U) := by
  by_cases h0 : degU G U v = 0
  · left; left; exact ⟨v, hv, by unfold defM; omega⟩
  · have hdv1 : degU G U v = 1 := by omega
    have hmv3 : defM G U v = 3 := by unfold defM; omega
    obtain ⟨u₀, hu0_sing⟩ := Finset.card_eq_one.mp hdv1
    have hu0_mem : u₀ ∈ U.filter (G.Adj v) := by rw [hu0_sing]; exact mem_singleton_self u₀
    obtain ⟨hu0U, hvu0⟩ := mem_filter.mp hu0_mem
    have honly : ∀ u ∈ U, G.Adj v u ↔ u = u₀ := by
      intro u hu
      constructor
      · intro hadj
        have : u ∈ U.filter (G.Adj v) := mem_filter.mpr ⟨hu, hadj⟩
        rw [hu0_sing, mem_singleton] at this; exact this
      · rintro rfl; exact hvu0
    have hC_conn : IsConnSet G (U.erase v) := by
      obtain ⟨h1, _, _, hor⟩ := comp_erase_dichotomy hconn hv hu0U hvu0
      rcases hor with heq | ⟨u₁, hu1e, hu1not, hvu1, _, _, _, _⟩
      · exact heq ▸ h1
      · exfalso
        have hu1_eq : u₁ = u₀ := (honly u₁ (mem_of_mem_erase hu1e)).mp hvu1
        subst hu1_eq
        exact hu1not (mem_compOf_self hu1e)
    have h5 := ih (U.erase v) (card_erase_lt_of_mem hv) hC_conn
    by_cases hA : ConfigA U (defM G U)
    · exact Or.inl (Or.inl hA)
    · have hmax : ∀ u ∈ U, defM G U u ≤ defM G U v := by
        intro u hu
        by_contra hlt
        apply hA
        exact ⟨u, hu, by omega⟩
      rcases h5 with (hAc | hBc | hC2c | hC3c) | ⟨c, ck, Vcore, f, tail, hcore, hnd, hdis, hC, hedg⟩
      · obtain ⟨x, hx, h4⟩ := hAc
        have hdx := degU_erase_eq (G := G) hv hx
        have hmx3 : 3 ≤ defM G U x := by unfold defM at h4 ⊢; split_ifs at hdx <;> omega
        exact Or.inl (Or.inr (Or.inl ⟨v, hv, x, mem_of_mem_erase hx, (ne_of_mem_erase hx).symm,
          by omega, hmx3⟩))
      · obtain ⟨x, hx, y, hy, hxy, h3x, h3y⟩ := hBc
        by_cases hxu : x = u₀
        · have hyu : y ≠ u₀ := fun h => hxy (hxu.trans h.symm)
          have hvy : ¬ G.Adj v y := fun h => hyu ((honly y (mem_of_mem_erase hy)).mp h)
          have hdy := degU_erase_eq (G := G) hv hy
          rw [if_neg hvy, add_zero] at hdy
          exact Or.inl (Or.inr (Or.inl ⟨v, hv, y, mem_of_mem_erase hy, (ne_of_mem_erase hy).symm,
            by omega, by unfold defM at h3y ⊢; omega⟩))
        · have hvx : ¬ G.Adj v x := fun h => hxu ((honly x (mem_of_mem_erase hx)).mp h)
          have hdx := degU_erase_eq (G := G) hv hx
          rw [if_neg hvx, add_zero] at hdx
          exact Or.inl (Or.inr (Or.inl ⟨v, hv, x, mem_of_mem_erase hx, (ne_of_mem_erase hx).symm,
            by omega, by unfold defM at h3x ⊢; omega⟩))
      · rcases lift_configC2_max hno hv hmax hC2c with h4 | ⟨x, hx, y, hy, hxy, hvx, hvy, _⟩
        · exact Or.inl h4
        · exfalso
          exact hxy (((honly x (mem_of_mem_erase hx)).mp hvx).trans ((honly y (mem_of_mem_erase hy)).mp hvy).symm)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (lift_configC3_max hno hv hmax hC3c))))
      · cases tail with
        | nil =>
          have hCV : U.erase v = Vcore := by simpa using hC
          exact close_L0_sin hno hcore hv hCV hmax ⟨u₀, hCV ▸ mem_erase.mpr ⟨hvu0.ne.symm, hu0U⟩, hvu0⟩
        | cons p1 rest =>
          obtain ⟨pre, pL, htail⟩ := list_split_last (p1 :: rest) (List.cons_ne_nil _ _)
          rw [htail] at hnd hdis hC hedg
          have hpL_t : pL ∈ pre ++ [pL] := by simp
          have hpL_C : pL ∈ U.erase v := hC ▸ mem_union_right _ (List.mem_toFinset.mpr hpL_t)
          have hd_pL_C : degU G (U.erase v) pL = 1 := corePendant_degU_last hcore hnd hdis hC hedg
          by_cases hvpL : G.Adj v pL
          · right
            have hu0_eq : u₀ = pL := ((honly pL (mem_of_mem_erase hpL_C)).mp hvpL).symm
            have hvnotC : v ∉ U.erase v := notMem_erase v U
            have hvnotV : v ∉ Vcore := fun h => hvnotC (hC ▸ mem_union_left _ h)
            have hvnotT : v ∉ pre ++ [pL] := fun h => hvnotC (hC ▸ mem_union_right _ (List.mem_toFinset.mpr h))
            have hnd' : ((pre ++ [pL]) ++ [v]).Nodup :=
              List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, fun a ha b hb => by
                rw [List.mem_singleton.mp hb]; exact fun h => hvnotT (h ▸ ha)⟩
            have hdis' : ∀ z ∈ (pre ++ [pL]) ++ [v], z ∉ Vcore := by
              intro z hz
              rcases List.mem_append.mp hz with h | h
              · exact hdis z h
              · rw [List.mem_singleton.mp h]; exact hvnotV
            have hU' : U = Vcore ∪ ((pre ++ [pL]) ++ [v]).toFinset := by
              ext z
              simp only [mem_union, List.mem_toFinset, List.mem_append, List.mem_singleton]
              constructor
              · intro hz
                by_cases hzv : z = v
                · exact Or.inr (Or.inr hzv)
                · have hzC : z ∈ U.erase v := mem_erase.mpr ⟨hzv, hz⟩
                  rw [hC, mem_union, List.mem_toFinset, List.mem_append, List.mem_singleton] at hzC
                  tauto
              · rintro (hzV | hzT | rfl)
                · exact mem_of_mem_erase (hC ▸ mem_union_left _ hzV)
                · exact mem_of_mem_erase (hC ▸ mem_union_right _ (List.mem_toFinset.mpr (by simp [hzT])))
                · exact hv
            refine ⟨c, ck, Vcore, f, (pre ++ [pL]) ++ [v], hcore, hnd', hdis', hU', ?_⟩
            intro x hx y hy hnot
            have hlist_eq : f ck.rootIdx :: ((pre ++ [pL]) ++ [v]) = (f ck.rootIdx :: pre) ++ [pL, v] := by simp
            have hnd_all' : ((f ck.rootIdx :: pre) ++ [pL, v]).Nodup := by
              rw [← hlist_eq]
              exact List.nodup_cons.mpr ⟨fun h => hdis' _ h (isCore_mem hcore ck.rootIdx), hnd'⟩
            by_cases hxv : x = v
            · subst hxv
              rw [honly y hy, hu0_eq, hlist_eq, isAdjInList_last_eq hnd_all' y]
            · by_cases hyv : y = v
              · subst hyv
                rw [G.adj_comm, honly x hx, hu0_eq, hlist_eq]
                constructor
                · intro h; exact isAdjInList_symm ((isAdjInList_last_eq hnd_all' x).mpr h)
                · intro h; exact (isAdjInList_last_eq hnd_all' x).mp (isAdjInList_symm h)
              · have hxC : x ∈ U.erase v := mem_erase.mpr ⟨hxv, hx⟩
                have hyC : y ∈ U.erase v := mem_erase.mpr ⟨hyv, hy⟩
                rw [hedg x hxC y hyC hnot]
                have hiff := isAdjInList_append_iff (x := x) (y := y) (f ck.rootIdx :: pre) pL [v]
                rw [hlist_eq]
                change IsAdjInList x y (f ck.rootIdx :: (pre ++ [pL])) ↔ IsAdjInList x y ((f ck.rootIdx :: pre) ++ pL :: [v])
                rw [hiff]
                have hnotv : ¬ IsAdjInList x y [pL, v] := by
                  simp only [IsAdjInList, or_false]; rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
                  · exact hyv rfl
                  · exact hxv rfl
                simp [hnotv]
          · have hd_pL_U := degU_erase_eq (G := G) hv hpL_C
            rw [if_neg hvpL, add_zero, hd_pL_C] at hd_pL_U
            exact Or.inl (Or.inr (Or.inl ⟨v, hv, pL, mem_of_mem_erase hpL_C, (ne_of_mem_erase hpL_C).symm,
              by omega, by unfold defM; omega⟩))

-- Virtual edge graph restricted to C: G' = G[C] + edge(a, b) with weight ew
def addVirtEdgeOn (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (a b : Fin n) (hab : a ≠ b) :
    SimpleGraph (Fin n) where
  Adj u v := (u ∈ C ∧ v ∈ C) ∧ (G.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a))
  symm := ⟨fun u v h => ⟨⟨h.1.2, h.1.1⟩, by
    rcases h.2 with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  loopless := ⟨fun u h => by
    rcases h.2 with h1 | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact G.loopless.irrefl u h1
    · exact hab h2
    · exact hab h2.symm⟩

noncomputable def addVirtWeight (w : Sym2 (Fin n) → ZMod 3) (a b : Fin n) (ew : ZMod 3) :
    Sym2 (Fin n) → ZMod 3 :=
  fun e => if e = s(a, b) then ew else w e

lemma virt_mem_support_of_mem_edges {G : SimpleGraph (Fin n)} {x y u v : Fin n}
    {p : G.Walk x y} (h : s(u, v) ∈ p.edges) : u ∈ p.support ∧ v ∈ p.support := by
  induction p with
  | nil => simp at h
  | @cons a b c hab q ih =>
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with heq | hq
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩
    · obtain ⟨hu, hv⟩ := ih hq
      exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩

lemma virt_lift_path {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {C : Finset (Fin n)} {a b v : Fin n} {hab : a ≠ b} {ew : ZMod 3}
    (hvnot : v ∉ C) (hnadj : ¬ G.Adj a b) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hew : w s(v, a) + w s(v, b) = ew) :
    ∀ {x y : Fin n} (p : (addVirtEdgeOn G C a b hab).Walk x y),
      p.IsPath → InSet C p →
      ∃ q : G.Walk x y, q.IsPath ∧ InSet (insert v C) q ∧
        walkWeight w q = walkWeight (addVirtWeight w a b ew) p ∧
        p.length ≤ q.length ∧
        (∀ z ∈ q.support, z ∈ p.support ∨ z = v) ∧
        (v ∈ q.support → s(a, b) ∈ p.edges) := by
  intro x y p hp hip
  induction p with
  | nil =>
    exact ⟨Walk.nil, Walk.IsPath.nil, inSet_nil (mem_insert_of_mem (hip _ (by simp))), rfl,
      le_refl _, fun z hz => Or.inl hz, fun h => (hvnot (by simpa using (hip _ (by simpa using h)))).elim⟩
  | @cons u t z h r ih =>
    have hnd := List.nodup_cons.mp hp.support_nodup
    have hu_not_r : u ∉ r.support := hnd.1
    have hr_path : r.IsPath := (Walk.isPath_def _).mpr hnd.2
    have hr_in : InSet C r := fun s hs => hip s (List.mem_cons_of_mem _ hs)
    obtain ⟨q, hq_path, hq_in, hq_wt, hq_len, hq_sup, hq_v⟩ := ih hr_path hr_in
    have hu_not_q : u ∉ q.support := by
      intro hmem
      rcases hq_sup u hmem with h1 | h2
      · exact hu_not_r h1
      · exact hvnot (h2 ▸ h.1.1)
    rcases h.2 with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hne_ab : s(u, t) ≠ s(a, b) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnadj hG
        · exact hnadj hG.symm
      refine ⟨Walk.cons hG q, hq_path.cons hu_not_q,
        inSet_cons (mem_insert_of_mem h.1.1) hq_in, ?_, by simp; omega, ?_, ?_⟩
      · rw [walkWeight_cons, walkWeight_cons, hq_wt]; simp [addVirtWeight, hne_ab]
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hsq
        · exact Or.inl (by simp)
        · rcases hq_sup s hsq with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2
      · intro hvq
        rcases List.mem_cons.mp hvq with heq | hvq'
        · exact (hvnot (heq ▸ h.1.1)).elim
        · exact List.mem_cons_of_mem _ (hq_v hvq')
    · have hv_not_q : v ∉ q.support := fun hvq => hu_not_r (virt_mem_support_of_mem_edges (hq_v hvq)).1
      have hq1_path : (Walk.cons hvb q).IsPath := hq_path.cons hv_not_q
      have ha_not_q1 : u ∉ (Walk.cons hvb q).support := by
        rw [Walk.support_cons, List.mem_cons]; push Not
        exact ⟨hva.ne.symm, hu_not_q⟩
      refine ⟨Walk.cons hva.symm (Walk.cons hvb q), hq1_path.cons ha_not_q1,
        inSet_cons (mem_insert_of_mem h.1.1) (inSet_cons (mem_insert_self v C) hq_in), ?_,
        by simp; omega, ?_, fun _ => by simp⟩
      · rw [walkWeight_cons, walkWeight_cons, walkWeight_cons, hq_wt]
        simp only [addVirtWeight, ↓reduceIte]
        rw [Sym2.eq_swap (a := u) (b := v), ← add_assoc, hew]
      · intro s hs
        simp only [Walk.support_cons, List.mem_cons] at hs
        rcases hs with rfl | rfl | hsq
        · exact Or.inl (by simp)
        · exact Or.inr rfl
        · rcases hq_sup s hsq with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2
    · have hv_not_q : v ∉ q.support := fun hvq => hu_not_r (virt_mem_support_of_mem_edges (hq_v hvq)).2
      have hq1_path : (Walk.cons hva q).IsPath := hq_path.cons hv_not_q
      have hb_not_q1 : u ∉ (Walk.cons hva q).support := by
        rw [Walk.support_cons, List.mem_cons]; push Not
        exact ⟨hvb.ne.symm, hu_not_q⟩
      refine ⟨Walk.cons hvb.symm (Walk.cons hva q), hq1_path.cons hb_not_q1,
        inSet_cons (mem_insert_of_mem h.1.1) (inSet_cons (mem_insert_self v C) hq_in), ?_,
        by simp; omega, ?_, fun _ => by simp [Sym2.eq_swap]⟩
      · rw [walkWeight_cons, walkWeight_cons, walkWeight_cons, hq_wt]
        simp only [addVirtWeight, Sym2.eq_swap (a := u) (b := t), ↓reduceIte]
        rw [Sym2.eq_swap (a := u) (b := v), ← add_assoc, add_comm (w s(v, u)), hew]
      · intro s hs
        simp only [Walk.support_cons, List.mem_cons] at hs
        rcases hs with rfl | rfl | hsq
        · exact Or.inl (by simp)
        · exact Or.inr rfl
        · rcases hq_sup s hsq with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2

private lemma virt_walk_inSet {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {a b : Fin n} {hab : a ≠ b}
    {x y : Fin n} (q : (addVirtEdgeOn G C a b hab).Walk x y) (hx : x ∈ C) : InSet C q := by
  induction q with
  | nil => exact inSet_nil hx
  | @cons u t z h r ih => exact inSet_cons h.1.1 (ih h.1.2)

lemma virt_noZeroCycle {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {C : Finset (Fin n)} {a b v : Fin n} {hab : a ≠ b} {ew : ZMod 3}
    (hno : NoZeroCycle G w) (hvnot : v ∉ C) (hnadj : ¬ G.Adj a b)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hew : w s(v, a) + w s(v, b) = ew) :
    NoZeroCycle (addVirtEdgeOn G C a b hab) (addVirtWeight w a b ew) := by
  intro u c hc h0
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ t _ h q =>
    have hq_path : q.IsPath := (Walk.isPath_def _).mpr hc.support_nodup
    have hq_in : InSet C q := virt_walk_inSet q h.1.2
    have hlen3 : 3 ≤ (Walk.cons h q).length := hc.three_le_length
    have hq_len2 : 2 ≤ q.length := by simp only [Walk.length_cons] at hlen3; omega
    obtain ⟨q₀, hq0_path, _, hq0_wt, hq0_len, hq0_sup, hq0_v⟩ :=
      virt_lift_path hvnot hnadj hva hvb hew q hq_path hq_in
    have hedge_nd : (Walk.cons h q).edges.Nodup := hc.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hedge_nd
    rcases h.2 with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hne_ab : s(u, t) ≠ s(a, b) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnadj hG
        · exact hnadj hG.symm
      let p1 : G.Walk u t := Walk.cons hG .nil
      have hp1 : p1.IsPath := by simp [p1, hG.ne]
      have hinter : ∀ z ∈ p1.support, z ∈ q₀.support → z = u ∨ z = t := by
        intro z hz _; simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        exact hz
      have hcyc := isCycle_of_two_paths hp1 hq0_path hinter (Or.inr (hq_len2.trans hq0_len))
      apply hno u (p1.append q₀) hcyc
      rw [walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero, hq0_wt]
      rw [walkWeight_cons] at h0
      simpa [addVirtWeight, hne_ab] using h0
    · have hv_not : v ∉ q₀.support := fun hvq => hedge_nd.1 (hq0_v hvq)
      let p1 : G.Walk u t := Walk.cons hva.symm (Walk.cons hvb .nil)
      have hp1 : p1.IsPath := by rw [Walk.isPath_def]; simp [p1, hva.ne.symm, hab, hvb.ne]
      have hinter : ∀ z ∈ p1.support, z ∈ q₀.support → z = u ∨ z = t := by
        intro z hz hzq
        simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hv_not hzq).elim
        · exact Or.inr rfl
      have hcyc := isCycle_of_two_paths hp1 hq0_path hinter (Or.inl (by simp [p1]))
      apply hno u (p1.append q₀) hcyc
      rw [walkWeight_append, walkWeight_cons, walkWeight_cons, walkWeight_nil, add_zero, hq0_wt]
      rw [walkWeight_cons] at h0
      simp only [addVirtWeight, ↓reduceIte] at h0
      rw [Sym2.eq_swap (a := u) (b := v), hew]
      exact h0
    · have hv_not : v ∉ q₀.support := fun hvq => hedge_nd.1 (by simpa [Sym2.eq_swap] using hq0_v hvq)
      let p1 : G.Walk u t := Walk.cons hvb.symm (Walk.cons hva .nil)
      have hp1 : p1.IsPath := by rw [Walk.isPath_def]; simp [p1, hvb.ne.symm, hab.symm, hva.ne]
      have hinter : ∀ z ∈ p1.support, z ∈ q₀.support → z = u ∨ z = t := by
        intro z hz hzq
        simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hv_not hzq).elim
        · exact Or.inr rfl
      have hcyc := isCycle_of_two_paths hp1 hq0_path hinter (Or.inl (by simp [p1]))
      apply hno u (p1.append q₀) hcyc
      rw [walkWeight_append, walkWeight_cons, walkWeight_cons, walkWeight_nil, add_zero, hq0_wt]
      rw [walkWeight_cons] at h0
      simp only [addVirtWeight, Sym2.eq_swap (a := u) (b := t), ↓reduceIte] at h0
      rw [Sym2.eq_swap (a := u) (b := v), add_comm (w s(v, u)), hew]
      exact h0

lemma virt_isConnSet {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {a b : Fin n} {hab : a ≠ b}
    (hconn : IsConnSet G C) : IsConnSet (addVirtEdgeOn G C a b hab) C := by
  refine ⟨hconn.1, fun x hx y hy => ?_⟩
  obtain ⟨p, hp, hip⟩ := hconn.2 x hx y hy
  have lift : ∀ {u v : Fin n} (q : G.Walk u v), q.IsPath → InSet C q →
      ∃ q' : (addVirtEdgeOn G C a b hab).Walk u v, q'.IsPath ∧ InSet C q' ∧ q'.support = q.support := by
    intro u v q hq hiq
    induction q with
    | nil => exact ⟨Walk.nil, Walk.IsPath.nil, inSet_nil (hiq _ (by simp)), rfl⟩
    | @cons s t z hst r ih =>
      have hnd := List.nodup_cons.mp hq.support_nodup
      obtain ⟨r', hr', hir', hsup⟩ := ih ((Walk.isPath_def _).mpr hnd.2) (fun w hw => hiq w (List.mem_cons_of_mem _ hw))
      have hst' : (addVirtEdgeOn G C a b hab).Adj s t :=
        ⟨⟨hiq s (by simp), hiq t (by simp)⟩, Or.inl hst⟩
      exact ⟨Walk.cons hst' r', hr'.cons (by rw [hsup]; exact hnd.1),
        inSet_cons (hiq s (by simp)) hir', by rw [Walk.support_cons, hsup]; rfl⟩
  obtain ⟨p', hp', hip', _⟩ := lift p hp hip
  exact ⟨p', hp', hip'⟩

lemma virt_degU {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {a b : Fin n} {hab : a ≠ b}
    (ha : a ∈ C) (hb : b ∈ C) (hnadj : ¬ G.Adj a b) {u : Fin n} (hu : u ∈ C) :
    degU (addVirtEdgeOn G C a b hab) C u = degU G C u + if u = a ∨ u = b then 1 else 0 := by
  unfold degU
  by_cases hua : u = a
  · subst hua
    rw [if_pos (Or.inl rfl)]
    have heq : C.filter ((addVirtEdgeOn G C u b hab).Adj u) = insert b (C.filter (G.Adj u)) := by
      ext z; simp only [mem_filter, mem_insert, addVirtEdgeOn]
      constructor
      · rintro ⟨hz, ⟨_, _⟩, hG | ⟨_, rfl⟩ | ⟨h1, _⟩⟩
        · exact Or.inr ⟨hz, hG⟩
        · exact Or.inl rfl
        · exact (hab h1).elim
      · rintro (rfl | ⟨hz, hG⟩)
        · exact ⟨hb, ⟨ha, hb⟩, Or.inr (Or.inl ⟨trivial, rfl⟩)⟩
        · exact ⟨hz, ⟨ha, hz⟩, Or.inl hG⟩
    rw [heq, card_insert_of_notMem (by simp [hnadj])]
  · by_cases hub : u = b
    · subst hub
      rw [if_pos (Or.inr rfl)]
      have heq : C.filter ((addVirtEdgeOn G C a u hab).Adj u) = insert a (C.filter (G.Adj u)) := by
        ext z; simp only [mem_filter, mem_insert, addVirtEdgeOn]
        constructor
        · rintro ⟨hz, ⟨_, _⟩, hG | ⟨h1, _⟩ | ⟨_, rfl⟩⟩
          · exact Or.inr ⟨hz, hG⟩
          · exact (hab h1.symm).elim
          · exact Or.inl rfl
        · rintro (rfl | ⟨hz, hG⟩)
          · exact ⟨ha, ⟨hb, ha⟩, Or.inr (Or.inr ⟨trivial, rfl⟩)⟩
          · exact ⟨hz, ⟨hb, hz⟩, Or.inl hG⟩
      rw [heq, card_insert_of_notMem (by simp [G.adj_comm, hnadj])]
    · rw [if_neg (by simp [hua, hub]), add_zero]
      congr 1; ext z; simp only [mem_filter]
      constructor
      · rintro ⟨hz, _, h⟩
        refine ⟨hz, ?_⟩
        rcases h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · exact (hua h1).elim
        · exact (hub h1).elim
      · rintro ⟨hz, hG⟩
        exact ⟨hz, ⟨hu, hz⟩, Or.inl hG⟩

lemma virt_lift_twoPath {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {C : Finset (Fin n)} {a b v x y : Fin n} {hab : a ≠ b} {ew : ZMod 3}
    (hvnot : v ∉ C) (hnadj : ¬ G.Adj a b) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hew : w s(v, a) + w s(v, b) = ew)
    (htp : TwoPath (addVirtEdgeOn G C a b hab) (addVirtWeight w a b ew) C x y) :
    TwoPath G w (insert v C) x y := by
  obtain ⟨p₁, p₂, hp1, hi1, hp2, hi2, hne⟩ := htp
  obtain ⟨q₁, hq1, hj1, hw1, _, _, _⟩ := virt_lift_path hvnot hnadj hva hvb hew p₁ hp1 hi1
  obtain ⟨q₂, hq2, hj2, hw2, _, _, _⟩ := virt_lift_path hvnot hnadj hva hvb hew p₂ hp2 hi2
  exact ⟨q₁, q₂, hq1, hj1, hq2, hj2, by rw [hw1, hw2]; exact hne⟩

lemma virt_lift_threePath {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {C : Finset (Fin n)} {a b v x y : Fin n} {hab : a ≠ b} {ew : ZMod 3}
    (hvnot : v ∉ C) (hnadj : ¬ G.Adj a b) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hew : w s(v, a) + w s(v, b) = ew)
    (htp : ThreePath (addVirtEdgeOn G C a b hab) (addVirtWeight w a b ew) C x y) :
    ThreePath G w (insert v C) x y := by
  intro t
  obtain ⟨p, hp, hi, hw⟩ := htp t
  obtain ⟨q, hq, hj, hqw, _, _, _⟩ := virt_lift_path hvnot hnadj hva hvb hew p hp hi
  exact ⟨q, hq, hj, by rw [hqw, hw]⟩

end VirtualEdgeAndDeg2

/-! ### Section 6e: Deg-2 Discharges (Non-Adjacent Subdivision & Triangle) -/

section Deg2Discharges

variable {n : ℕ}

private def edgesOf : CoreKind → List (Nat × Nat × Nat)
  | .diamond => edgesDiamond
  | .k4 => edgesK4
  | .k23p => edgesK23p

private lemma core_edge_in_list (ck : CoreKind) (i j : Fin ck.size)
    (hne : ck.adj i.val j.val ≠ 0) :
    (i.val, j.val, ck.adj i.val j.val - 1) ∈ edgesOf ck ∨
    (j.val, i.val, ck.adj i.val j.val - 1) ∈ edgesOf ck := by
  cases ck <;> fin_cases i <;> fin_cases j <;> simp [edgesOf, edgesDiamond, edgesK4, edgesK23p,
    CoreKind.adj, adjDiamond, adjK4, adjK23p] at hne ⊢

private lemma core_adj_zero_of_ge (ck : CoreKind) {i j : Nat} (h : 5 ≤ i ∨ 5 ≤ j) :
    ck.adj i j = 0 := by
  have hb : ∀ (a k : Nat), k ≤ 4 → 5 ≤ a → Nat.beq a k = false := fun a k hk ha => by
    rw [Bool.eq_false_iff]; intro h1; have := nat_beq_true.mp h1; omega
  have hlt : ∀ (a : Nat), 5 ≤ a → Nat.blt a 2 = false := fun a ha => by
    rw [Bool.eq_false_iff]; intro h1; have := Nat.blt_eq.mp h1; omega
  have hle4 : ∀ (a : Nat), 5 ≤ a → Nat.ble 4 a = true := fun a ha => by
    simp [Nat.ble_eq]; omega
  cases ck with
  | diamond =>
    unfold CoreKind.adj adjDiamond
    rcases h with hi | hj
    · simp [hb i 2 (by omega) hi, hb i 3 (by omega) hi, hlt i hi]
    · simp [hb j 2 (by omega) hj, hb j 3 (by omega) hj, hlt j hj]
  | k4 =>
    unfold CoreKind.adj adjK4
    rcases h with hi | hj
    · simp [hle4 i hi]
    · simp [hle4 j hj]
  | k23p =>
    unfold CoreKind.adj adjK23p
    rcases h with hi | hj
    · simp [hb i 0 (by omega) hi, hb i 1 (by omega) hi, hb i 2 (by omega) hi,
        hb i 3 (by omega) hi, hb i 4 (by omega) hi]
    · simp [hb j 0 (by omega) hj, hb j 1 (by omega) hj, hb j 2 (by omega) hj,
        hb j 3 (by omega) hj, hb j 4 (by omega) hj]

private lemma core_adj_symm (ck : CoreKind) (i j : Nat) : ck.adj i j = ck.adj j i := by
  by_cases hi : i < 5
  · by_cases hj : j < 5
    · cases ck with
      | diamond => exact (show ∀ a b : Fin 5, adjDiamond 1 a.val b.val = adjDiamond 1 b.val a.val by decide) ⟨i, hi⟩ ⟨j, hj⟩
      | k4 => exact (show ∀ a b : Fin 5, adjK4 a.val b.val = adjK4 b.val a.val by decide) ⟨i, hi⟩ ⟨j, hj⟩
      | k23p => exact (show ∀ a b : Fin 5, adjK23p a.val b.val = adjK23p b.val a.val by decide) ⟨i, hi⟩ ⟨j, hj⟩
    · rw [core_adj_zero_of_ge ck (Or.inr (by omega)), core_adj_zero_of_ge ck (Or.inl (by omega))]
  · rw [core_adj_zero_of_ge ck (Or.inl (by omega)), core_adj_zero_of_ge ck (Or.inr (by omega))]

private lemma subdiv_core_one {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U C : Finset (Fin n)} {u₂ p q : Fin n} {hpq : p ≠ q}
    {ck : CoreKind} {f : Fin ck.size → Fin n}
    (hno : NoZeroCycle G w) (hu2 : u₂ ∈ U) (hC : C = U.erase u₂)
    (hpC : p ∈ C) (hqC : q ∈ C) (hnadj : ¬ G.Adj p q)
    (hup : G.Adj u₂ p) (huq : G.Adj u₂ q)
    (honly : ∀ z ∈ C, G.Adj u₂ z ↔ z = p ∨ z = q)
    (hcore : IsCore (addVirtEdgeOn G C p q hpq)
      (addVirtWeight w p q (w s(u₂, p) + w s(u₂, q))) 1 ck C f) :
    FiveState G w U (defM G U) := by
  let G' := addVirtEdgeOn G C p q hpq
  let ewZ : ZMod 3 := w s(u₂, p) + w s(u₂, q)
  let w' := addVirtWeight w p q ewZ
  have hu2_not : u₂ ∉ C := hC ▸ notMem_erase u₂ U
  have hCsub : C ⊆ U := hC ▸ erase_subset u₂ U
  have hdegU_eq : ∀ z ∈ C, degU G U z = degU G' C z := by
    intro z hz
    have h1 := degU_erase_eq (G := G) hu2 (hC ▸ hz)
    have h2 := virt_degU (G := G) (hab := hpq) hpC hqC hnadj hz
    rw [← hC] at h1
    rw [h1, h2]
    congr 1
    by_cases h : G.Adj u₂ z
    · rw [if_pos h, if_pos ((honly z hz).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((honly z hz).mpr h'))]
  have hdeg_u2 : degU G U u₂ = 2 := by
    have heq : U.filter (G.Adj u₂) = {p, q} := by
      ext z; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hzU, hadj⟩
        exact (honly z (hC ▸ mem_erase.mpr ⟨hadj.ne.symm, hzU⟩)).mp hadj
      · rintro (rfl | rfl)
        · exact ⟨hCsub hpC, hup⟩
        · exact ⟨hCsub hqC, huq⟩
    unfold degU; rw [heq, card_pair hpq]
  -- Find indices ip, iq such that f ip = p, f iq = q
  obtain ⟨ip, _, hip⟩ := mem_image.mp (hcore.2.2.1 ▸ hpC)
  obtain ⟨iq, _, hiq⟩ := mem_image.mp (hcore.2.2.1 ▸ hqC)
  have hipq : ip ≠ iq := fun h => hpq (hip.symm.trans (congrArg f h |>.trans hiq))
  have hadj_pq : G'.Adj (f ip) (f iq) := by
    rw [hip, hiq]; exact ⟨⟨hpC, hqC⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hne_adj : ck.adj ip.val iq.val ≠ 0 := (hcore.2.2.2 ip iq).1.mp hadj_pq
  -- Helper: given (u, v) in edgesOf ck with {f u, f v} = {p, q}, run subdiv check!
  have run_edge : ∀ (iu iv : Fin ck.size),
      (iu.val, iv.val, ck.adj iu.val iv.val - 1) ∈ edgesOf ck →
      ((f iu = p ∧ f iv = q) ∨ (f iu = q ∧ f iv = p)) →
      FiveState G w U (defM G U) := by
    intro iu iv hedge hpair
    have hiu_v : iu ≠ iv := fun h => by
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpq (h1.symm.trans (congrArg f h |>.trans h2))
      · exact hpq.symm (h1.symm.trans (congrArg f h |>.trans h2))
    have hne_uv : ck.adj iu.val iv.val ≠ 0 := by
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hcore.2.1 (h1.trans hip.symm), hcore.2.1 (h2.trans hiq.symm)]; exact hne_adj
      · rw [hcore.2.1 (h1.trans hiq.symm), hcore.2.1 (h2.trans hip.symm), core_adj_symm]; exact hne_adj
    have hgu : G.Adj u₂ (f iu) := by rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
    have hgv : G.Adj u₂ (f iv) := by rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> assumption
    have hsym_eq : s(f iu, f iv) = s(p, q) := by
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]
    have hew_eq : w s(u₂, f iu) + w s(u₂, f iv) = ((ck.adj iu.val iv.val - 1 : Nat) : ZMod 3) := by
      have hw' : w' s(f iu, f iv) = if ck.adj iu.val iv.val = 1 then 0 else 1 := (hcore.2.2.2 iu iv).2 hne_uv
      have h1 : w' s(f iu, f iv) = ewZ := by simp [w', addVirtWeight, hsym_eq]
      have h2 : w s(u₂, f iu) + w s(u₂, f iv) = ewZ := by
        rcases hpair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> simp [ewZ, h1', h2', add_comm]
      rw [h2, ← h1, hw']
      rcases core_adj_val_1_or_2 ck iu iv hne_uv with h | h <;> simp [h]
    let ew := ck.adj iu.val iv.val - 1
    let w1 := (w s(u₂, f iu)).val
    let w2 := (ew + 3 - w1) % 3
    have hw1_lt : w1 < 3 := (w s(u₂, f iu)).val_lt
    have hew_lt : ew < 3 := by rcases core_adj_val_1_or_2 ck iu iv hne_uv with h | h <;> simp [ew, h]
    have hw2_eq : ((w2 : Nat) : ZMod 3) = w s(u₂, f iv) := by
      have hsum : ((w1 : Nat) : ZMod 3) + ((w2 : Nat) : ZMod 3) = ((ew : Nat) : ZMod 3) := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, show (w1 + (ew + 3 - w1) % 3) % 3 = ew % 3 by omega,
          Nat.mod_eq_of_lt hew_lt]
      have hw1z : ((w1 : Nat) : ZMod 3) = w s(u₂, f iu) := ZMod.natCast_zmod_val _
      rw [hw1z] at hsum
      exact add_left_cancel (hsum.trans hew_eq.symm)
    -- Helper: real G edge on core pairs other than {iu, iv}
    have hcore_real : ∀ (a b : Fin ck.size),
        ¬ ((a = iu ∧ b = iv) ∨ (a = iv ∧ b = iu)) →
        ck.adj a.val b.val ≠ 0 →
        G.Adj (f a) (f b) ∧ w s(f a, f b) = ((ck.adj a.val b.val - 1 : Nat) : ZMod 3) := by
      intro a b hnot hne_ab
      have hne_s : s(f a, f b) ≠ s(p, q) := by
        intro heq
        rw [← hsym_eq, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hnot (Or.inl ⟨hcore.2.1 h1, hcore.2.1 h2⟩)
        · exact hnot (Or.inr ⟨hcore.2.1 h1, hcore.2.1 h2⟩)
      have hadj' : G'.Adj (f a) (f b) := (hcore.2.2.2 a b).1.mpr hne_ab
      have hadjG : G.Adj (f a) (f b) := by
        rcases hadj'.2 with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hG
        · exact (hne_s (by simp [h1, h2])).elim
        · exact (hne_s (by simp [h1, h2, Sym2.eq_swap])).elim
      have hw' : w' s(f a, f b) = if ck.adj a.val b.val = 1 then 0 else 1 := (hcore.2.2.2 a b).2 hne_ab
      have hw_eq : w s(f a, f b) = w' s(f a, f b) := by simp [w', addVirtWeight, hne_s]
      rw [hw_eq, hw']
      rcases core_adj_val_1_or_2 ck a b hne_ab with h1 | h2
      · exact ⟨hadjG, by simp [h1]⟩
      · exact ⟨hadjG, by simp [h2]⟩
    -- Build EdgeRealizer for adjSubdiv!
    let addF : Fin (ck.size + 1) → Fin n := fun ⟨i, _⟩ => if h : i < ck.size then f ⟨i, h⟩ else u₂
    have haddF_inj : Function.Injective addF := by
      intro ⟨a, ha⟩ ⟨b, hb⟩ heq
      simp only [addF] at heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.ext (congrArg (Fin.val (n := ck.size)) (hcore.2.1 heq))
      · exact (hu2_not (heq ▸ isCore_mem hcore ⟨a, h1⟩)).elim
      · exact (hu2_not (heq.symm ▸ isCore_mem hcore ⟨b, h2⟩)).elim
      · exact Fin.ext (show a = b by omega)
    have haddF_mem : ∀ i : Fin (ck.size + 1), addF i ∈ U := fun ⟨i, _⟩ => by
      dsimp only [addF]; split_ifs with h
      · exact hCsub (isCore_mem hcore ⟨i, h⟩)
      · exact hu2
    have hblt_self : Nat.blt ck.size ck.size = false := by
      rw [Bool.eq_false_iff]; intro h; have := Nat.blt_eq.mp h; omega
    have Rsub : EdgeRealizer G w U addF (adjSubdiv ck.size ck.adj iu.val iv.val w1 w2) := by
      refine EdgeRealizer.ofDirect (by omega) haddF_inj haddF_mem (fun ⟨a, ha⟩ ⟨b, hb⟩ hne => ?_)
      simp only [adjSubdiv, addF] at hne ⊢
      by_cases has : a < ck.size
      · by_cases hbs : b < ck.size
        · rw [dif_pos has, dif_pos hbs]
          have h1 : (Nat.blt a ck.size && Nat.blt b ck.size) = true := by
            simp [Nat.blt_eq, has, hbs]
          rw [if_pos h1] at hne ⊢
          by_cases huv : ((Nat.beq a iu.val && Nat.beq b iv.val) || (Nat.beq a iv.val && Nat.beq b iu.val)) = true
          · rw [if_pos huv] at hne; exact (hne rfl).elim
          · rw [if_neg huv] at hne ⊢
            have hnot : ¬ ((⟨a, has⟩ = iu ∧ ⟨b, hbs⟩ = iv) ∨ (⟨a, has⟩ = iv ∧ ⟨b, hbs⟩ = iu)) := by
              intro h; apply huv
              simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true]
              rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact Or.inl ⟨congrArg Fin.val h1', congrArg Fin.val h2'⟩
              · exact Or.inr ⟨congrArg Fin.val h1', congrArg Fin.val h2'⟩
            exact hcore_real ⟨a, has⟩ ⟨b, hbs⟩ hnot hne
        · have hb_eq : b = ck.size := by omega
          subst hb_eq
          rw [dif_pos has, dif_neg (by omega)]
          have h1 : (Nat.blt a ck.size && Nat.blt ck.size ck.size) = false := by rw [hblt_self, Bool.and_false]
          rw [h1] at hne ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
          by_cases hau : a = iu.val
          · have h2 : ((Nat.beq a ck.size && Nat.beq ck.size iu.val) || (Nat.beq a iu.val && Nat.beq ck.size ck.size)) = true := by
              simp [hau]
            rw [if_pos h2] at hne ⊢
            have hfa : f ⟨a, has⟩ = f iu := congrArg f (Fin.ext hau)
            rw [hfa]
            exact ⟨hgu.symm, by rw [Sym2.eq_swap]; simp [w1]⟩
          · have h2 : ((Nat.beq a ck.size && Nat.beq ck.size iu.val) || (Nat.beq a iu.val && Nat.beq ck.size ck.size)) = false := by
              rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h; omega
            rw [h2] at hne ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
            by_cases hav : a = iv.val
            · have h3 : ((Nat.beq a ck.size && Nat.beq ck.size iv.val) || (Nat.beq a iv.val && Nat.beq ck.size ck.size)) = true := by
                simp [hav]
              rw [if_pos h3] at hne ⊢
              have hfa : f ⟨a, has⟩ = f iv := congrArg f (Fin.ext hav)
              rw [hfa]
              exact ⟨hgv.symm, by rw [Sym2.eq_swap]; simpa using hw2_eq.symm⟩
            · have h3 : ((Nat.beq a ck.size && Nat.beq ck.size iv.val) || (Nat.beq a iv.val && Nat.beq ck.size ck.size)) = false := by
                rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h; omega
              rw [h3] at hne; simp at hne
      · have ha_eq : a = ck.size := by omega
        subst ha_eq
        by_cases hbs : b < ck.size
        · rw [dif_neg (by omega), dif_pos hbs]
          have h1 : (Nat.blt ck.size ck.size && Nat.blt b ck.size) = false := by rw [hblt_self, Bool.false_and]
          rw [h1] at hne ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
          by_cases hbu : b = iu.val
          · have h2 : ((Nat.beq ck.size ck.size && Nat.beq b iu.val) || (Nat.beq ck.size iu.val && Nat.beq b ck.size)) = true := by
              simp [hbu]
            rw [if_pos h2] at hne ⊢
            have hfb : f ⟨b, hbs⟩ = f iu := congrArg f (Fin.ext hbu)
            rw [hfb]
            exact ⟨hgu, by simp [w1]⟩
          · have h2 : ((Nat.beq ck.size ck.size && Nat.beq b iu.val) || (Nat.beq ck.size iu.val && Nat.beq b ck.size)) = false := by
              rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h; omega
            rw [h2] at hne ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
            by_cases hbv : b = iv.val
            · have h3 : ((Nat.beq ck.size ck.size && Nat.beq b iv.val) || (Nat.beq ck.size iv.val && Nat.beq b ck.size)) = true := by
                simp [hbv]
              rw [if_pos h3] at hne ⊢
              have hfb : f ⟨b, hbs⟩ = f iv := congrArg f (Fin.ext hbv)
              rw [hfb]
              exact ⟨hgv, by simpa using hw2_eq.symm⟩
            · have h3 : ((Nat.beq ck.size ck.size && Nat.beq b iv.val) || (Nat.beq ck.size iv.val && Nat.beq b ck.size)) = false := by
                rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h; omega
              rw [h3] at hne; simp at hne
        · have hb_eq : b = ck.size := by omega
          subst hb_eq
          have h2 : Nat.beq ck.size iu.val = false := nat_beq_false.mpr (by omega)
          have h3 : Nat.beq ck.size iv.val = false := nat_beq_false.mpr (by omega)
          simp [hblt_self, h2, h3] at hne
    have hm_sub : ∀ i : Fin (ck.size + 1),
        (if Nat.blt i.val ck.size then 4 - ck.deg i.val else 2) ≤ defM G U (addF i) := by
      intro ⟨i, hi⟩
      simp only [addF]
      by_cases his : i < ck.size
      · rw [if_pos (Nat.blt_eq.mpr his), dif_pos his]
        have hd := hdegU_eq (f ⟨i, his⟩) (isCore_mem hcore ⟨i, his⟩)
        have hc := isCore_degU hcore ⟨i, his⟩
        unfold defM; rw [hd, hc]
      · rw [if_neg (by simp [Nat.blt_eq]; omega), dif_neg his]
        unfold defM; rw [hdeg_u2]
    cases ck with
    | diamond =>
      left
      have hchk := all3_true (List.all_eq_true.mp grpChk0.2.2.2.2.2.2.2.1 (iu.val, iv.val, ew) hedge) hw1_lt
      exact sound_pool_list hno Rsub hm_sub (by decide) wf_subdiv_diamond hchk
    | k23p =>
      left
      have hchk := all3_true (List.all_eq_true.mp grpChk0.2.2.2.2.2.2.2.2.2 (iu.val, iv.val, ew) hedge) hw1_lt
      exact sound_pool_list hno Rsub hm_sub (by decide) wf_subdiv_k23p hchk
    | k4 =>
      have hchk := all3_true (List.all_eq_true.mp grpChk0.2.2.2.2.2.2.2.2.1 (iu.val, iv.val, ew) hedge) hw1_lt
      by_cases hskip : (Nat.beq ew 0 && Nat.beq w1 0) = true
      · -- Subdividing 0-edge (0,2) or (1,3) of K4 with w1=0, w2=0 produces K_{2,3}+e!
        right
        simp only [Bool.and_eq_true, nat_beq_true] at hskip
        obtain ⟨hew0, hw10⟩ := hskip
        have hw1z : w s(u₂, f iu) = 0 := by rw [← ZMod.natCast_zmod_val (w s(u₂, f iu))]; simp [w1, hw10]
        have hw2z : w s(u₂, f iv) = 0 := by rw [← hw2_eq]; simp [w2, hew0, hw10]
        have h02_or_13 : (iu.val = 0 ∧ iv.val = 2) ∨ (iu.val = 1 ∧ iv.val = 3) := by
          simp only [edgesOf, edgesK4, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hedge
          rcases hedge with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          all_goals omega
        have mkK23p : ∀ (d e : Fin 4),
            ({iu, iv, d, e} : Finset (Fin 4)) = Finset.univ →
            iu ≠ d → iu ≠ e → iv ≠ d → iv ≠ e → d ≠ e →
            adjK4 d.val e.val = 1 →
            adjK4 iu.val d.val = 2 → adjK4 iu.val e.val = 2 →
            adjK4 iv.val d.val = 2 → adjK4 iv.val e.val = 2 →
            ConfigCorePendant G w U := by
          intro d e huniv had hae hbd hbe hde hde1 had2 hae2 hbd2 hbe2
          have hna_d : ¬ G.Adj u₂ (f d) := fun h => by
            rcases (honly (f d) (isCore_mem hcore d)).mp h with h1 | h1
            · rcases hpair with ⟨hp', _⟩ | ⟨_, hp'⟩
              · exact had (hcore.2.1 (h1.trans hp'.symm)).symm
              · exact hbd (hcore.2.1 (h1.trans hp'.symm)).symm
            · rcases hpair with ⟨_, hq'⟩ | ⟨hq', _⟩
              · exact hbd (hcore.2.1 (h1.trans hq'.symm)).symm
              · exact had (hcore.2.1 (h1.trans hq'.symm)).symm
          have hna_e : ¬ G.Adj u₂ (f e) := fun h => by
            rcases (honly (f e) (isCore_mem hcore e)).mp h with h1 | h1
            · rcases hpair with ⟨hp', _⟩ | ⟨_, hp'⟩
              · exact hae (hcore.2.1 (h1.trans hp'.symm)).symm
              · exact hbe (hcore.2.1 (h1.trans hp'.symm)).symm
            · rcases hpair with ⟨_, hq'⟩ | ⟨hq', _⟩
              · exact hbe (hcore.2.1 (h1.trans hq'.symm)).symm
              · exact hae (hcore.2.1 (h1.trans hq'.symm)).symm
          have hna_ab : ¬ G.Adj (f iu) (f iv) := by
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]; exact hnadj
            · rw [h1, h2, G.adj_comm]; exact hnadj
          have hde_r := hcore_real d e (fun h => h.elim (fun h1 => had h1.1.symm) (fun h1 => hbd h1.1.symm)) (by change adjK4 d.val e.val ≠ 0; omega)
          have had_r := hcore_real iu d (fun h => h.elim (fun h1 => hbd h1.2.symm) (fun h1 => hiu_v h1.1)) (by change adjK4 iu.val d.val ≠ 0; omega)
          have hae_r := hcore_real iu e (fun h => h.elim (fun h1 => hbe h1.2.symm) (fun h1 => hiu_v h1.1)) (by change adjK4 iu.val e.val ≠ 0; omega)
          have hbd_r := hcore_real iv d (fun h => h.elim (fun h1 => hiu_v h1.1.symm) (fun h1 => had h1.2.symm)) (by change adjK4 iv.val d.val ≠ 0; omega)
          have hbe_r := hcore_real iv e (fun h => h.elim (fun h1 => hiu_v h1.1.symm) (fun h1 => hae h1.2.symm)) (by change adjK4 iv.val e.val ≠ 0; omega)
          let g : Fin 5 → Fin n := fun i => match i.val with | 0 => u₂ | 1 => f iu | 2 => f iv | 3 => f d | _ => f e
          have hg_inj : Function.Injective g := by
            intro x y heq
            fin_cases x <;> fin_cases y <;> simp only [g] at heq
            all_goals first
              | rfl
              | exact (hu2_not (heq ▸ isCore_mem hcore _)).elim
              | exact (hu2_not (heq.symm ▸ isCore_mem hcore _)).elim
              | exact (hiu_v (hcore.2.1 heq)).elim | exact (hiu_v (hcore.2.1 heq).symm).elim
              | exact (had (hcore.2.1 heq)).elim | exact (had (hcore.2.1 heq).symm).elim
              | exact (hae (hcore.2.1 heq)).elim | exact (hae (hcore.2.1 heq).symm).elim
              | exact (hbd (hcore.2.1 heq)).elim | exact (hbd (hcore.2.1 heq).symm).elim
              | exact (hbe (hcore.2.1 heq)).elim | exact (hbe (hcore.2.1 heq).symm).elim
              | exact (hde (hcore.2.1 heq)).elim | exact (hde (hcore.2.1 heq).symm).elim
          have hU_img : U = Finset.univ.image g := by
            ext z; simp only [mem_image, mem_univ, true_and]
            constructor
            · intro hz
              by_cases hzu : z = u₂
              · exact ⟨0, hzu.symm⟩
              · have hzC : z ∈ C := hC ▸ mem_erase.mpr ⟨hzu, hz⟩
                rw [hcore.2.2.1, mem_image] at hzC; obtain ⟨k, _, rfl⟩ := hzC
                have hk : k ∈ ({iu, iv, d, e} : Finset (Fin 4)) := huniv ▸ mem_univ k
                simp only [mem_insert, mem_singleton] at hk
                rcases hk with rfl | rfl | rfl | rfl
                · exact ⟨1, rfl⟩
                · exact ⟨2, rfl⟩
                · exact ⟨3, rfl⟩
                · exact ⟨4, rfl⟩
            · rintro ⟨i, rfl⟩
              fin_cases i <;> simp only [g]
              · exact hu2
              · exact hCsub (isCore_mem hcore iu)
              · exact hCsub (isCore_mem hcore iv)
              · exact hCsub (isCore_mem hcore d)
              · exact hCsub (isCore_mem hcore e)
          have hcore_new : IsCore G w 1 .k23p U g := by
            refine ⟨by decide, hg_inj, hU_img, fun x y => ?_⟩
            fin_cases x <;> fin_cases y <;> simp only [g, CoreKind.adj]
            all_goals first
              | exact ⟨iff_of_false (G.loopless.irrefl _) (by decide), fun h => absurd h (by decide)⟩
              | exact ⟨iff_of_true hgu (by decide), fun _ => by rw [hw1z]; rfl⟩
              | exact ⟨iff_of_true hgu.symm (by decide), fun _ => by rw [Sym2.eq_swap, hw1z]; rfl⟩
              | exact ⟨iff_of_true hgv (by decide), fun _ => by rw [hw2z]; rfl⟩
              | exact ⟨iff_of_true hgv.symm (by decide), fun _ => by rw [Sym2.eq_swap, hw2z]; rfl⟩
              | exact ⟨iff_of_false hna_d (by decide), fun h => absurd h (by decide)⟩
              | exact ⟨iff_of_false (fun h => hna_d h.symm) (by decide), fun h => absurd h (by decide)⟩
              | exact ⟨iff_of_false hna_e (by decide), fun h => absurd h (by decide)⟩
              | exact ⟨iff_of_false (fun h => hna_e h.symm) (by decide), fun h => absurd h (by decide)⟩
              | exact ⟨iff_of_false hna_ab (by decide), fun h => absurd h (by decide)⟩
              | exact ⟨iff_of_false (fun h => hna_ab h.symm) (by decide), fun h => absurd h (by decide)⟩
              | exact ⟨iff_of_true hde_r.1 (by decide), fun _ => by rw [hde_r.2]; simp [CoreKind.adj, hde1]; rfl⟩
              | exact ⟨iff_of_true hde_r.1.symm (by decide), fun _ => by rw [Sym2.eq_swap, hde_r.2]; simp [CoreKind.adj, hde1]; rfl⟩
              | exact ⟨iff_of_true had_r.1 (by decide), fun _ => by rw [had_r.2]; simp [CoreKind.adj, had2]; rfl⟩
              | exact ⟨iff_of_true had_r.1.symm (by decide), fun _ => by rw [Sym2.eq_swap, had_r.2]; simp [CoreKind.adj, had2]; rfl⟩
              | exact ⟨iff_of_true hae_r.1 (by decide), fun _ => by rw [hae_r.2]; simp [CoreKind.adj, hae2]; rfl⟩
              | exact ⟨iff_of_true hae_r.1.symm (by decide), fun _ => by rw [Sym2.eq_swap, hae_r.2]; simp [CoreKind.adj, hae2]; rfl⟩
              | exact ⟨iff_of_true hbd_r.1 (by decide), fun _ => by rw [hbd_r.2]; simp [CoreKind.adj, hbd2]; rfl⟩
              | exact ⟨iff_of_true hbd_r.1.symm (by decide), fun _ => by rw [Sym2.eq_swap, hbd_r.2]; simp [CoreKind.adj, hbd2]; rfl⟩
              | exact ⟨iff_of_true hbe_r.1 (by decide), fun _ => by rw [hbe_r.2]; simp [CoreKind.adj, hbe2]; rfl⟩
              | exact ⟨iff_of_true hbe_r.1.symm (by decide), fun _ => by rw [Sym2.eq_swap, hbe_r.2]; simp [CoreKind.adj, hbe2]; rfl⟩
          exact ⟨1, .k23p, U, g, [], hcore_new, List.nodup_nil, fun _ h => (List.not_mem_nil h).elim,
            by simp, fun _ hx _ hy hnot => by rcases hnot with h | h <;> exact (h (by assumption)).elim⟩
        rcases h02_or_13 with ⟨h0, h2⟩ | ⟨h1, h3⟩
        · have hiu0 : iu = 0 := Fin.ext h0
          have hiv2 : iv = 2 := Fin.ext h2
          exact mkK23p 1 3 (by rw [hiu0, hiv2]; decide)
            (by rw [hiu0]; decide) (by rw [hiu0]; decide) (by rw [hiv2]; decide) (by rw [hiv2]; decide) (by decide)
            (by decide) (by rw [hiu0]; decide) (by rw [hiu0]; decide) (by rw [hiv2]; decide) (by rw [hiv2]; decide)
        · have hiu1 : iu = 1 := Fin.ext h1
          have hiv3 : iv = 3 := Fin.ext h3
          exact mkK23p 0 2 (by rw [hiu1, hiv3]; decide)
            (by rw [hiu1]; decide) (by rw [hiu1]; decide) (by rw [hiv3]; decide) (by rw [hiv3]; decide) (by decide)
            (by decide) (by rw [hiu1]; decide) (by rw [hiu1]; decide) (by rw [hiv3]; decide) (by rw [hiv3]; decide)
      · left
        have hf : (Nat.beq ew 0 && Nat.beq w1 0) = false := Bool.eq_false_iff.mpr hskip
        dsimp only [ew, w1] at hf
        rw [hf] at hchk; simp only [Bool.false_or] at hchk
        have hm4 : ∀ i : Fin 5, (if Nat.blt i.val 4 then 1 else 2) ≤ defM G U (addF i) := fun i => by
          have h := hm_sub i
          simpa [CoreKind.deg, degK4] using h
        exact sound_pool_list hno Rsub hm4 (by decide) wf_subdiv_k4 hchk
  rcases core_edge_in_list ck ip iq hne_adj with h1 | h2
  · exact run_edge ip iq h1 (Or.inl ⟨hip, hiq⟩)
  · have h2' : (iq.val, ip.val, ck.adj iq.val ip.val - 1) ∈ edgesOf ck := by
      rw [core_adj_symm]; exact h2
    exact run_edge iq ip h2' (Or.inr ⟨hiq, hip⟩)

lemma deg2_nonadj_discharge {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {u₂ p q : Fin n}
    (hno : NoZeroCycle G w) (h2conn : IsTwoConn G U) (hmin2 : ∀ u ∈ U, 2 ≤ degU G U u)
    (hu2 : u₂ ∈ U) (hp : p ∈ U.erase u₂) (hq : q ∈ U.erase u₂)
    (hpq : p ≠ q) (hnadj : ¬ G.Adj p q)
    (hup : G.Adj u₂ p) (huq : G.Adj u₂ q)
    (honly : ∀ z ∈ U.erase u₂, G.Adj u₂ z ↔ z = p ∨ z = q)
    (ih_all : ∀ (G' : SimpleGraph (Fin n)) (w' : Sym2 (Fin n) → ZMod 3) (U' : Finset (Fin n)),
      U'.card < U.card → NoZeroCycle G' w' → IsConnSet G' U' → FiveState G' w' U' (defM G' U')) :
    FiveState G w U (defM G U) := by
  let C := U.erase u₂
  let G' := addVirtEdgeOn G C p q hpq
  let ewZ : ZMod 3 := w s(u₂, p) + w s(u₂, q)
  let w' := addVirtWeight w p q ewZ
  have hu2_not : u₂ ∉ C := notMem_erase u₂ U
  have hCsub : C ⊆ U := erase_subset u₂ U
  have hins : insert u₂ C = U := insert_erase hu2
  have hno' : NoZeroCycle G' w' := virt_noZeroCycle hno hu2_not hnadj hup huq rfl
  have hconn' : IsConnSet G' C := virt_isConnSet (h2conn u₂ hu2)
  have hdeg_eq : ∀ z ∈ C, degU G U z = degU G' C z := by
    intro z hz
    have h1 := degU_erase_eq (G := G) hu2 hz
    have h2 := virt_degU (G := G) (hab := hpq) hp hq hnadj hz
    rw [h1, h2]
    congr 1
    by_cases h : G.Adj u₂ z
    · rw [if_pos h, if_pos ((honly z hz).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((honly z hz).mpr h'))]
  have hm_eq : ∀ z ∈ C, defM G' C z = defM G U z := fun z hz => by unfold defM; rw [hdeg_eq z hz]
  rcases ih_all G' w' C (card_erase_lt_of_mem hu2) hno' hconn' with
      (⟨x, hx, h4⟩ | ⟨x, hx, y, hy, hxy, h3x, h3y⟩ | ⟨x, hx, y, hy, hxy, h2x, h2y, htp⟩ |
        ⟨x, hx, y, hy, hxy, h1x, h1y, htp⟩) |
      ⟨c, ck, Vcore, f, tail, hcore, hnd, hdis, hCV, hedg⟩
  · exact Or.inl (Or.inl ⟨x, hCsub hx, hm_eq x hx ▸ h4⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨x, hCsub hx, y, hCsub hy, hxy, hm_eq x hx ▸ h3x, hm_eq y hy ▸ h3y⟩))
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨x, hCsub hx, y, hCsub hy, hxy, hm_eq x hx ▸ h2x, hm_eq y hy ▸ h2y,
      hins ▸ virt_lift_twoPath hu2_not hnadj hup huq rfl htp⟩)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨x, hCsub hx, y, hCsub hy, hxy, hm_eq x hx ▸ h1x, hm_eq y hy ▸ h1y,
      hins ▸ virt_lift_threePath hu2_not hnadj hup huq rfl htp⟩)))
  · cases tail with
    | nil =>
      have hCV' : C = Vcore := by simpa using hCV
      subst hCV'
      rcases isCore_to_one hcore with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact subdiv_core_one hno hu2 rfl hp hq hnadj hup huq honly h1
      · apply fiveState_neg
        have h2' : IsCore (addVirtEdgeOn G C p q hpq)
            (addVirtWeight (fun e => -w e) p q ((fun e => -w e) s(u₂, p) + (fun e => -w e) s(u₂, q))) 1 ck C f := by
          have heq : addVirtWeight (fun e => -w e) p q (-w s(u₂, p) + -w s(u₂, q)) = fun e => -w' e := by
            funext e; unfold w' addVirtWeight; split_ifs <;> ring
          rw [heq]; exact h2
        exact subdiv_core_one (noZeroCycle_neg hno) hu2 rfl hp hq hnadj hup huq honly h2'
    | cons p1 rest =>
      exfalso
      obtain ⟨pre, pL, htail⟩ := list_split_last (p1 :: rest) (List.cons_ne_nil _ _)
      rw [htail] at hnd hdis hCV hedg
      have hpL_C : pL ∈ C := hCV ▸ mem_union_right _ (List.mem_toFinset.mpr (by simp))
      have hd1 : degU G' C pL = 1 := corePendant_degU_last hcore hnd hdis hCV hedg
      have hd2 := hmin2 pL (hCsub hpL_C)
      rw [hdeg_eq pL hpL_C, hd1] at hd2
      omega

end Deg2Discharges

/-! ### Section 6f: Deg-2 Triangle Discharge -/

section Deg2Triangle

variable {n : ℕ}

-- Disjoint-set 2-path + 2-path -> zero cycle contradiction!
lemma disjoint_twoPath_zeroCycle {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {A B : Finset (Fin n)} {p q p' q' : Fin n}
    (hno : NoZeroCycle G w) (hdis : Disjoint A B)
    (hpA : p ∈ A) (hqA : q ∈ A) (hp'B : p' ∈ B) (_hq'B : q' ∈ B)
    (hpq : p ≠ q) (hp'q' : p' ≠ q')
    (hpp' : G.Adj p p') (hqq' : G.Adj q q')
    (htpA : TwoPath G w A p q) (htpB : TwoPath G w B p' q') : False := by
  obtain ⟨r₁, r₂, hr1, hi1, hr2, hi2, hner⟩ := htpA
  obtain ⟨s₁, s₂, hs1, hj1, hs2, hj2, hnes⟩ := htpB
  have hner' : walkWeight w r₁ + w s(p, p') + w s(q, q') ≠ walkWeight w r₂ + w s(p, p') + w s(q, q') :=
    fun h => hner (add_right_cancel (add_right_cancel h))
  have mkCyc : ∀ (r : G.Walk p q) (s : G.Walk p' q'),
      r.IsPath → InSet A r → s.IsPath → InSet B s →
      walkWeight w r + w s(p, p') + w s(q, q') + walkWeight w s ≠ 0 := by
    intro r s hr hir hs his h0
    have hq_not_s : q ∉ s.reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]
      exact fun h => Finset.disjoint_left.mp hdis hqA (his q h)
    have hqs : (Walk.cons hqq' s.reverse).IsPath := hs.reverse.cons hq_not_s
    have hp_not_qs : p ∉ (Walk.cons hqq' s.reverse).support := by
      rw [Walk.support_cons, List.mem_cons]; push Not
      exact ⟨hpq, fun h => Finset.disjoint_left.mp hdis hpA (his p (by simpa [Walk.support_reverse] using h))⟩
    have hqsp : ((Walk.cons hqq' s.reverse).append (Walk.cons hpp'.symm .nil)).IsPath := by
      refine isPath_append_of_inter hqs (by simp [hpp'.ne.symm]) (fun z hz1 hz2 => ?_)
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
      rcases hz2 with rfl | rfl
      · rfl
      · exact (hp_not_qs hz1).elim
    have hlen : 2 ≤ ((Walk.cons hqq' s.reverse).append (Walk.cons hpp'.symm .nil)).length := by
      rw [Walk.length_append, Walk.length_cons, Walk.length_cons, Walk.length_nil]; omega
    have hinter : ∀ z ∈ r.support, z ∈ ((Walk.cons hqq' s.reverse).append (Walk.cons hpp'.symm .nil)).support →
        z = p ∨ z = q := by
      intro z hzr hzq
      rcases mem_support_append_iff'.mp hzq with h1 | h2
      · rw [Walk.support_cons, List.mem_cons] at h1
        rcases h1 with rfl | h1'
        · exact Or.inr rfl
        · exact (Finset.disjoint_left.mp hdis (hir z hzr) (his z (by simpa [Walk.support_reverse] using h1'))).elim
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact (Finset.disjoint_left.mp hdis (hir z hzr) hp'B).elim
        · exact Or.inl rfl
    have hcyc := isCycle_of_two_paths hr hqsp hinter (Or.inr hlen)
    apply hno p (r.append ((Walk.cons hqq' s.reverse).append (Walk.cons hpp'.symm .nil))) hcyc
    rw [walkWeight_append, walkWeight_append, walkWeight_cons, walkWeight_reverse, walkWeight_cons,
      walkWeight_nil, add_zero, Sym2.eq_swap (a := p') (b := p)]
    linear_combination h0
  rcases cauchy_davenport_zmod3 hner' hnes 0 with h | h | h | h
  · exact mkCyc r₁ s₁ hr1 hi1 hs1 hj1 h.symm
  · exact mkCyc r₁ s₂ hr1 hi1 hs2 hj2 h.symm
  · exact mkCyc r₂ s₁ hr2 hi2 hs1 hj1 h.symm
  · exact mkCyc r₂ s₂ hr2 hi2 hs2 hj2 h.symm

-- Close diamond + w(p,q)=0 (supports BOTH L=0 direct edge f0-p and L>=1 compressed tail f0~>p!)
private lemma close_deg2_tri_diamond_w0 {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {c : ZMod 3} {Vcore U tInt : Finset (Fin n)} {f : Fin 4 → Fin n} {p q u₂ : Fin n}
    (hno : NoZeroCycle G w) (hcore : IsCore G w c .diamond Vcore f)
    (hVsub : Vcore ⊆ U) (hpU : p ∈ U) (hqU : q ∈ U) (hu2U : u₂ ∈ U)
    (hpnot : p ∉ Vcore) (hqnot : q ∉ Vcore) (hu2not : u₂ ∉ Vcore)
    (hpq : p ≠ q) (hpu2 : p ≠ u₂) (hqu2 : q ≠ u₂)
    (htInt_disj : ∀ z ∈ tInt, z ∉ Vcore ∧ z ≠ p ∧ z ≠ q ∧ z ≠ u₂)
    (p04 : G.Walk (f 0) p) (hp04_path : p04.IsPath) (hp04_in : InSet U p04)
    (hp04_int : ∀ z ∈ p04.support, z ≠ f 0 → z ≠ p → z ∈ tInt)
    (h1q : G.Adj (f 1) q) (hpq_adj : G.Adj p q) (hwpq : w s(p, q) = 0)
    (hup : G.Adj u₂ p) (huq : G.Adj u₂ q) (hwup : w s(u₂, p) = 1) (hwuq : w s(u₂, q) = 1)
    (hm0 : 1 ≤ defM G U (f 0)) (hm1 : 1 ≤ defM G U (f 1))
    (hm2 : 1 ≤ defM G U (f 2)) (hm3 : 1 ≤ defM G U (f 3))
    (hmp : 1 ≤ defM G U p) (hmq : 1 ≤ defM G U q) (hmu2 : 2 ≤ defM G U u₂) :
    Close4 G w U (defM G U) := by
  let g : Fin 7 → Fin n := fun i => match i.val with
    | 0 => f 0 | 1 => f 1 | 2 => f 2 | 3 => f 3 | 4 => p | 5 => q | _ => u₂
  have hg_inj : Function.Injective g := by
    intro a b heq
    fin_cases a <;> fin_cases b <;> simp only [g] at heq
    all_goals first
      | rfl
      | exact (hpnot (heq ▸ isCore_mem hcore _)).elim
      | exact (hpnot (heq.symm ▸ isCore_mem hcore _)).elim
      | exact (hqnot (heq ▸ isCore_mem hcore _)).elim
      | exact (hqnot (heq.symm ▸ isCore_mem hcore _)).elim
      | exact (hu2not (heq ▸ isCore_mem hcore _)).elim
      | exact (hu2not (heq.symm ▸ isCore_mem hcore _)).elim
      | exact (hpq heq).elim | exact (hpq heq.symm).elim
      | exact (hpu2 heq).elim | exact (hpu2 heq.symm).elim
      | exact (hqu2 heq).elim | exact (hqu2 heq.symm).elim
      | exact (by have := hcore.2.1 heq; revert this; decide)
  let cc := c.val
  let wpp := (walkWeight w p04).val
  let wqq := (w s(f 1, q)).val
  have hcc_mem : cc ∈ ([1, 2] : List Nat) := by
    rcases zmod3_cases c with rfl | rfl | rfl
    · exact (hcore.1 rfl).elim
    · change (1 : ZMod 3).val ∈ ([1, 2] : List Nat); decide
    · change (2 : ZMod 3).val ∈ ([1, 2] : List Nat); decide
  have hcc_cast : ((cc : Nat) : ZMod 3) = c := ZMod.natCast_zmod_val c
  have hwpp_lt : wpp < 3 := (walkWeight w p04).val_lt
  have hwqq_lt : wqq < 3 := (w s(f 1, q)).val_lt
  have hg_lt4 : ∀ (i : Fin 7) (hi : i.val < 4), g i = f ⟨i.val, hi⟩ := by
    intro i hi; fin_cases i <;> first | rfl | exact (by revert hi; decide : False).elim
  have hcore_d : ∀ (a b : Fin 4), adjDiamond cc a.val b.val ≠ 0 →
      G.Adj (f a) (f b) ∧ w s(f a, f b) = ((adjDiamond cc a.val b.val - 1 : Nat) : ZMod 3) := by
    intro a b hne
    have hs := hcore.2.2.2 a b
    have hneq1 : CoreKind.diamond.adj a.val b.val ≠ 0 := by
      have hall : ∀ (k : Fin 2) (x y : Fin 4), adjDiamond (k.val + 1) x.val y.val ≠ 0 ↔ adjDiamond 1 x.val y.val ≠ 0 := by decide
      rcases zmod3_cases c with rfl | rfl | rfl
      · exact (hcore.1 rfl).elim
      · exact (hall 0 a b).mp hne
      · exact (hall 1 a b).mp hne
    refine ⟨hs.1.mpr hneq1, ?_⟩
    rw [hs.2 hneq1]
    have hval1 : adjDiamond cc a.val b.val = 1 ↔ CoreKind.diamond.adj a.val b.val = 1 := by
      have hall : ∀ (k : Fin 2) (x y : Fin 4), adjDiamond (k.val + 1) x.val y.val = 1 ↔ adjDiamond 1 x.val y.val = 1 := by decide
      rcases zmod3_cases c with rfl | rfl | rfl
      · exact (hcore.1 rfl).elim
      · exact hall 0 a b
      · exact hall 1 a b
    by_cases h1 : CoreKind.diamond.adj a.val b.val = 1
    · rw [if_pos h1, hval1.mpr h1]; rfl
    · rw [if_neg h1]
      have hcc_eq : adjDiamond cc a.val b.val = cc + 1 := by
        have hall : ∀ (k : Fin 2) (x y : Fin 4),
            adjDiamond (k.val + 1) x.val y.val ≠ 0 → adjDiamond (k.val + 1) x.val y.val ≠ 1 →
            adjDiamond (k.val + 1) x.val y.val = (k.val + 1) + 1 := by decide
        rcases zmod3_cases c with rfl | rfl | rfl
        · exact (hcore.1 rfl).elim
        · exact hall 0 a b hne (fun h => h1 (hval1.mp h))
        · exact hall 1 a b hne (fun h => h1 (hval1.mp h))
      rw [hcc_eq]; simp [hcc_cast]
  have R : EdgeRealizer G w U g (adjDeg2TriD cc wpp wqq) := {
    inj := hg_inj
    mem := fun i => by
      fin_cases i <;> simp only [g]
      · exact hVsub (isCore_mem hcore 0)
      · exact hVsub (isCore_mem hcore 1)
      · exact hVsub (isCore_mem hcore 2)
      · exact hVsub (isCore_mem hcore 3)
      · exact hpU
      · exact hqU
      · exact hu2U
    tA := 0
    tB := 4
    tInt := tInt
    tInt_disj := fun z hz i => by
      obtain ⟨hV, hp', hq', hu'⟩ := htInt_disj z hz
      fin_cases i <;> simp only [g]
      · exact fun h => hV (h ▸ isCore_mem hcore 0)
      · exact fun h => hV (h ▸ isCore_mem hcore 1)
      · exact fun h => hV (h ▸ isCore_mem hcore 2)
      · exact fun h => hV (h ▸ isCore_mem hcore 3)
      · exact hp'
      · exact hq'
      · exact hu'
    step := fun a b hne => by
      have mkEdge : ∀ {x y : Fin n} (hadj : G.Adj x y) (hxU : x ∈ U) (hyU : y ∈ U)
          {val : Nat} (hwt : w s(x, y) = ((val - 1 : Nat) : ZMod 3)),
          ∃ r : G.Walk x y, r.IsPath ∧ InSet U r ∧ walkWeight w r = ((val - 1 : Nat) : ZMod 3) ∧
            (∀ z ∈ r.support, z ≠ x → z ≠ y → ((a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0)) ∧ z ∈ tInt) := by
        intro x y hadj hxU hyU val hwt
        refine ⟨Walk.cons hadj .nil, by simp [hadj.ne], inSet_cons hxU (inSet_nil hyU),
          by simp [walkWeight_cons, walkWeight_nil, hwt], fun z hz hzx hzy => ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact (hzx rfl).elim
        · exact (hzy rfl).elim
      by_cases ha4 : a.val < 4
      · by_cases hb4 : b.val < 4
        · have hcond : (Nat.blt a.val 4 && Nat.blt b.val 4) = true := by simp [Nat.blt_eq, ha4, hb4]
          simp only [adjDeg2TriD, hcond, ↓reduceIte] at hne ⊢
          rw [hg_lt4 a ha4, hg_lt4 b hb4]
          obtain ⟨hadj, hwt⟩ := hcore_d ⟨a.val, ha4⟩ ⟨b.val, hb4⟩ hne
          exact mkEdge hadj (hVsub (isCore_mem hcore ⟨a.val, ha4⟩)) (hVsub (isCore_mem hcore ⟨b.val, hb4⟩)) hwt
        · have hnot : (Nat.blt a.val 4 && Nat.blt b.val 4) = false := by
            rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, Nat.blt_eq] at h; omega
          simp only [adjDeg2TriD, hnot, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          by_cases ha0 : a = 0 ∧ b = 4
          · rcases ha0 with ⟨rfl, rfl⟩
            exact ⟨p04, hp04_path, hp04_in, by simp [wpp], fun z hz h1 h2 => ⟨Or.inl ⟨rfl, rfl⟩, hp04_int z hz h1 h2⟩⟩
          · by_cases ha1 : a = 1 ∧ b = 5
            · rcases ha1 with ⟨rfl, rfl⟩
              exact mkEdge h1q (hVsub (isCore_mem hcore 1)) hqU (by simp [wqq])
            · exfalso; apply hne
              have hne1 : ((Nat.beq a.val 0 && Nat.beq b.val 4) || (Nat.beq a.val 4 && Nat.beq b.val 0)) = false := by
                rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h
                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact ha0 ⟨Fin.ext h1, Fin.ext h2⟩
                · omega
              have hne2 : ((Nat.beq a.val 1 && Nat.beq b.val 5) || (Nat.beq a.val 5 && Nat.beq b.val 1)) = false := by
                rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h
                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact ha1 ⟨Fin.ext h1, Fin.ext h2⟩
                · omega
              have hne3 : ((Nat.beq a.val 4 && Nat.beq b.val 5) || (Nat.beq a.val 5 && Nat.beq b.val 4)) = false := by
                rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h; omega
              have hne4 : ((Nat.beq a.val 6 && (Nat.beq b.val 4 || Nat.beq b.val 5)) ||
                  (Nat.beq b.val 6 && (Nat.beq a.val 4 || Nat.beq a.val 5))) = false := by
                rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h; omega
              simp [hne1, hne2, hne3, hne4]
      · have hnot : (Nat.blt a.val 4 && Nat.blt b.val 4) = false := by
          rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, Nat.blt_eq] at h; omega
        simp only [adjDeg2TriD, hnot, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        have ha_outer : a = 4 ∨ a = 5 ∨ a = 6 := by
          have := a.isLt; rcases (show a.val = 4 ∨ a.val = 5 ∨ a.val = 6 by omega) with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rcases ha_outer with rfl | rfl | rfl
        · -- a = 4 (vertex p): adjacent to 0 (f 0), 5 (q), 6 (u2)
          by_cases hb0 : b = 0
          · subst hb0
            exact ⟨p04.reverse, hp04_path.reverse, inSet_reverse hp04_in, by simp [walkWeight_reverse, wpp],
              fun z hz h1 h2 => ⟨Or.inr ⟨rfl, rfl⟩, hp04_int z (by simpa [Walk.support_reverse] using hz) h2 h1⟩⟩
          · by_cases hb5 : b = 5
            · subst hb5; exact mkEdge hpq_adj hpU hqU (by simp [hwpq])
            · by_cases hb6 : b = 6
              · subst hb6; exact mkEdge hup.symm hpU hu2U (by rw [Sym2.eq_swap]; simp [hwup])
              · exfalso; apply hne
                have hb_ne0 : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
                have hb_ne5 : b.val ≠ 5 := fun h => hb5 (Fin.ext h)
                have hb_ne6 : b.val ≠ 6 := fun h => hb6 (Fin.ext h)
                have h1 : Nat.beq b.val 0 = false := nat_beq_false.mpr hb_ne0
                have h2 : Nat.beq b.val 5 = false := nat_beq_false.mpr hb_ne5
                have h3 : Nat.beq b.val 6 = false := nat_beq_false.mpr hb_ne6
                simp [h1, h2, h3]
        · -- a = 5 (vertex q): adjacent to 1 (f 1), 4 (p), 6 (u2)
          by_cases hb1 : b = 1
          · subst hb1; exact mkEdge h1q.symm hqU (hVsub (isCore_mem hcore 1)) (by rw [Sym2.eq_swap]; simp [wqq])
          · by_cases hb4 : b = 4
            · subst hb4; exact mkEdge hpq_adj.symm hqU hpU (by rw [Sym2.eq_swap]; simp [hwpq])
            · by_cases hb6 : b = 6
              · subst hb6; exact mkEdge huq.symm hqU hu2U (by rw [Sym2.eq_swap]; simp [hwuq])
              · exfalso; apply hne
                have h1 : Nat.beq b.val 1 = false := nat_beq_false.mpr (fun h => hb1 (Fin.ext h))
                have h2 : Nat.beq b.val 4 = false := nat_beq_false.mpr (fun h => hb4 (Fin.ext h))
                have h3 : Nat.beq b.val 6 = false := nat_beq_false.mpr (fun h => hb6 (Fin.ext h))
                simp [h1, h2, h3]
        · -- a = 6 (vertex u2): adjacent to 4 (p), 5 (q)
          by_cases hb4 : b = 4
          · subst hb4; exact mkEdge hup hu2U hpU (by simp [hwup])
          · by_cases hb5 : b = 5
            · subst hb5; exact mkEdge huq hu2U hqU (by simp [hwuq])
            · exfalso; apply hne
              have h1 : Nat.beq b.val 4 = false := nat_beq_false.mpr (fun h => hb4 (Fin.ext h))
              have h2 : Nat.beq b.val 5 = false := nat_beq_false.mpr (fun h => hb5 (Fin.ext h))
              simp [h1, h2]
  }
  have hm_g : ∀ i : Fin 7, (match i.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 2) ≤ defM G U (g i) := by
    intro i; fin_cases i <;> simp only [g] <;> assumption
  have hchk := all3_true (all3_true (List.all_eq_true.mp grpChk3.2.2.2.2.2.2.2 cc hcc_mem) hwpp_lt) hwqq_lt
  exact sound_pool_list hno R hm_g (by decide) wf_deg2_tri_diamond_w0 hchk

-- Helper: if S ⊆ U, x ∈ S, y ∈ U \ S, and no edge of U goes between S and U \ S, then U is not connected
private lemma not_isConnSet_of_sep {G : SimpleGraph (Fin n)} {U S : Finset (Fin n)} {x y : Fin n}
    (hxU : x ∈ U) (hxS : x ∈ S) (hyU : y ∈ U) (hyS : y ∉ S)
    (hno_cross : ∀ a ∈ S, ∀ b ∈ U, b ∉ S → ¬ G.Adj a b) : ¬ IsConnSet G U := by
  intro hconn
  obtain ⟨p, _, hip⟩ := hconn.2 x hxU y hyU
  have aux : ∀ {u v : Fin n} (q : G.Walk u v), InSet U q → u ∈ S → v ∈ S := by
    intro u v q hiq hu
    induction q with
    | nil => exact hu
    | @cons a b c hab r ih =>
      have hbS : b ∈ S := by
        by_contra hbnot
        exact hno_cross a hu b (hiq b (by simp)) hbnot hab
      exact ih (fun z hz => hiq z (List.mem_cons_of_mem _ hz)) hbS
  exact hyS (aux p hip hxS)

-- Helper: deg2 triangle W = U \ {u2, p, q} discharge with c = 1 (w(u2,p) = w(u2,q) = 1)
private lemma deg2_tri_stalled_one {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {u₂ p q : Fin n}
    (hno : NoZeroCycle G w) (h2conn : IsTwoConn G U) (hmin2 : ∀ u ∈ U, 2 ≤ degU G U u)
    (hcard4 : 4 ≤ U.card)
    (hu2 : u₂ ∈ U) (hp : p ∈ U.erase u₂) (hq : q ∈ U.erase u₂)
    (hpq : p ≠ q) (hadj : G.Adj p q) (hup : G.Adj u₂ p) (huq : G.Adj u₂ q)
    (honly_u2 : ∀ z ∈ U.erase u₂, G.Adj u₂ z ↔ z = p ∨ z = q)
    (hdp3 : degU G U p = 3) (hdq3 : degU G U q = 3)
    (hwup : w s(u₂, p) = 1) (hwuq : w s(u₂, q) = 1)
    (ih : ∀ U' : Finset (Fin n), U'.card < U.card → IsConnSet G U' → FiveState G w U' (defM G U')) :
    FiveState G w U (defM G U) := by
  have hpU : p ∈ U := mem_of_mem_erase hp
  have hqU : q ∈ U := mem_of_mem_erase hq
  have hpu2 : p ≠ u₂ := ne_of_mem_erase hp
  have hqu2 : q ≠ u₂ := ne_of_mem_erase hq
  have hdu2 : degU G U u₂ = 2 := by
    have heq : U.filter (G.Adj u₂) = {p, q} := by
      ext z; simp only [mem_filter, mem_insert, mem_singleton]
      exact ⟨fun ⟨hz, h⟩ => (honly_u2 z (mem_erase.mpr ⟨h.ne.symm, hz⟩)).mp h,
        fun h => h.elim (fun h1 => h1 ▸ ⟨hpU, hup⟩) (fun h1 => h1 ▸ ⟨hqU, huq⟩)⟩
    unfold degU; rw [heq, card_pair hpq]
  have hmu2 : defM G U u₂ = 2 := by unfold defM; rw [hdu2]
  have hmp1 : defM G U p = 1 := by unfold defM; rw [hdp3]
  have hmq1 : defM G U q = 1 := by unfold defM; rw [hdq3]
  have hwpq_ne1 : w s(p, q) ≠ 1 := by
    intro h1
    have hcyc := isCycle_cons_append_edge (p := Walk.cons hadj .nil) hpq hup huq.symm (by simp [hadj.ne])
      (by simp [hpu2.symm, hqu2.symm])
    apply hno u₂ _ hcyc
    rw [walkWeight_cons, walkWeight_append, walkWeight_cons, walkWeight_cons, walkWeight_nil, walkWeight_nil,
      add_zero, add_zero, Sym2.eq_swap (a := q) (b := u₂), hwup, hwuq, h1]; decide
  let H : Finset (Fin n) := {u₂, p, q}
  let W : Finset (Fin n) := U \ H
  have hHsub : H ⊆ U := by
    intro z hz; simp only [H, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hHcard : H.card = 3 := by
    rw [card_insert_of_notMem, card_pair hpq]
    simp [hpu2.symm, hqu2.symm]
  have hWsub : W ⊆ U := sdiff_subset
  have hdisHW : Disjoint H W := disjoint_sdiff
  have hWcard : W.card = U.card - 3 := by rw [card_sdiff_of_subset hHsub, hHcard]
  have hWlt : W.card < U.card := by omega
  -- Unique neighbor p' of p in W, and unique neighbor q' of q in W
  have hpf : (W.filter (G.Adj p)).card = 1 := by
    have heq : U.filter (G.Adj p) = {u₂, q} ∪ W.filter (G.Adj p) := by
      ext z; simp only [mem_filter, mem_union, mem_insert, mem_singleton, W, mem_sdiff, H]
      constructor
      · rintro ⟨hz, had⟩
        by_cases hzu : z = u₂
        · exact Or.inl (Or.inl hzu)
        · by_cases hzq : z = q
          · exact Or.inl (Or.inr hzq)
          · exact Or.inr ⟨⟨hz, by simp [hzu, hzq, had.ne.symm]⟩, had⟩
      · rintro ((rfl | rfl) | ⟨⟨hz, _⟩, had⟩)
        · exact ⟨hu2, hup.symm⟩
        · exact ⟨hqU, hadj⟩
        · exact ⟨hz, had⟩
    have hdj : Disjoint ({u₂, q} : Finset (Fin n)) (W.filter (G.Adj p)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have h1 := (mem_sdiff.mp (mem_filter.mp hz2).1).2
      simp only [mem_insert, mem_singleton] at hz1
      rcases hz1 with rfl | rfl <;> exact h1 (by simp [H])
    unfold degU at hdp3
    rw [heq, card_union_of_disjoint hdj, card_pair hqu2.symm] at hdp3
    omega
  have hqf : (W.filter (G.Adj q)).card = 1 := by
    have heq : U.filter (G.Adj q) = {u₂, p} ∪ W.filter (G.Adj q) := by
      ext z; simp only [mem_filter, mem_union, mem_insert, mem_singleton, W, mem_sdiff, H]
      constructor
      · rintro ⟨hz, had⟩
        by_cases hzu : z = u₂
        · exact Or.inl (Or.inl hzu)
        · by_cases hzp : z = p
          · exact Or.inl (Or.inr hzp)
          · exact Or.inr ⟨⟨hz, by simp [hzu, hzp, had.ne.symm]⟩, had⟩
      · rintro ((rfl | rfl) | ⟨⟨hz, _⟩, had⟩)
        · exact ⟨hu2, huq.symm⟩
        · exact ⟨hpU, hadj.symm⟩
        · exact ⟨hz, had⟩
    have hdj : Disjoint ({u₂, p} : Finset (Fin n)) (W.filter (G.Adj q)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have h1 := (mem_sdiff.mp (mem_filter.mp hz2).1).2
      simp only [mem_insert, mem_singleton] at hz1
      rcases hz1 with rfl | rfl <;> exact h1 (by simp [H])
    unfold degU at hdq3
    rw [heq, card_union_of_disjoint hdj, card_pair hpu2.symm] at hdq3
    omega
  obtain ⟨p', hp'_sing⟩ := Finset.card_eq_one.mp hpf
  obtain ⟨q', hq'_sing⟩ := Finset.card_eq_one.mp hqf
  obtain ⟨hp'W, hpp'⟩ := mem_filter.mp (hp'_sing ▸ mem_singleton_self p')
  obtain ⟨hq'W, hqq'⟩ := mem_filter.mp (hq'_sing ▸ mem_singleton_self q')
  have honly_pW : ∀ z ∈ W, G.Adj p z ↔ z = p' := fun z hz => by
    constructor
    · intro h; exact mem_singleton.mp (hp'_sing ▸ mem_filter.mpr ⟨hz, h⟩)
    · rintro rfl; exact hpp'
  have honly_qW : ∀ z ∈ W, G.Adj q z ↔ z = q' := fun z hz => by
    constructor
    · intro h; exact mem_singleton.mp (hq'_sing ▸ mem_filter.mpr ⟨hz, h⟩)
    · rintro rfl; exact hqq'
  have hno_u2W : ∀ z ∈ W, ¬ G.Adj u₂ z := fun z hz h => by
    have hzH := (mem_sdiff.mp hz).2
    have hze : z ∈ U.erase u₂ := mem_erase.mpr ⟨fun hzu => hzH (by simp [H, hzu]), hWsub hz⟩
    rcases (honly_u2 z hze).mp h with rfl | rfl <;> exact hzH (by simp [H])
  -- Subcase A: p' = q'
  by_cases hp'q' : p' = q'
  · subst hp'q'
    by_cases hW1 : W = {p'}
    · -- U = {u2, p, q, p'} (4-vertex diamond!)
      have hp'U : p' ∈ U := hWsub hp'W
      have hp'_notH : p' ∉ H := (mem_sdiff.mp hp'W).2
      have hdp'2 : degU G U p' = 2 := by
        have heq : U.filter (G.Adj p') = {p, q} := by
          ext z; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hz, had⟩
            by_cases hzH : z ∈ H
            · simp only [H, mem_insert, mem_singleton] at hzH
              rcases hzH with rfl | rfl | rfl
              · exact (hno_u2W p' hp'W had.symm).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
            · have hzW : z ∈ W := mem_sdiff.mpr ⟨hz, hzH⟩
              rw [hW1, mem_singleton] at hzW
              exact (G.ne_of_adj had hzW.symm).elim
          · rintro (rfl | rfl)
            · exact ⟨hpU, hpp'.symm⟩
            · exact ⟨hqU, hqq'.symm⟩
        unfold degU; rw [heq, card_pair hpq]
      have hmp'2 : defM G U p' = 2 := by unfold defM; rw [hdp'2]
      have hpu2_p' : p' ≠ u₂ := fun h => hp'_notH (by simp [H, h])
      have hp'p : p' ≠ p := fun h => hp'_notH (by simp [H, h])
      have hp'q : p' ≠ q := fun h => hp'_notH (by simp [H, h])
      rcases zmod3_cases (w s(p, q)) with hwpq0 | hwpq1 | hwpq2
      · -- w(p, q) = 0
        by_cases hweq : w s(p', p) = w s(p', q)
        · rcases zmod3_cases (w s(p', p)) with ha0 | ha1 | ha2
          · exfalso -- triangle p'-p-q has weight 0
            have hcyc := isCycle_cons_append_edge (p := Walk.cons hadj .nil) hpq hpp'.symm hqq' (by simp [hadj.ne]) (by simp [hp'p, hp'q])
            apply hno p' _ hcyc
            rw [walkWeight_cons, walkWeight_append, walkWeight_cons, walkWeight_cons, walkWeight_nil, walkWeight_nil,
              add_zero, add_zero, Sym2.eq_swap (a := q) (b := p'), ← hweq, ha0, hwpq0]; decide
          · -- IsCore G w 1 .diamond U ![u2, p', p, q]!
            right
            let f : Fin 4 → Fin n := fun i => match i.val with | 0 => u₂ | 1 => p' | 2 => p | _ => q
            have hf_inj : Function.Injective f := by
              intro a b heq; fin_cases a <;> fin_cases b <;> simp only [f] at heq
              all_goals first
                | rfl
                | exact (hpu2_p' heq.symm).elim | exact (hpu2_p' heq).elim
                | exact (hpu2 heq.symm).elim | exact (hpu2 heq).elim
                | exact (hqu2 heq.symm).elim | exact (hqu2 heq).elim
                | exact (hp'p heq).elim | exact (hp'p heq.symm).elim
                | exact (hp'q heq).elim | exact (hp'q heq.symm).elim
                | exact (hpq heq).elim | exact (hpq heq.symm).elim
            have hU_img : U = Finset.univ.image f := by
              ext z; simp only [mem_image, mem_univ, true_and]
              constructor
              · intro hz
                by_cases hzH : z ∈ H
                · simp only [H, mem_insert, mem_singleton] at hzH
                  rcases hzH with rfl | rfl | rfl
                  · exact ⟨0, rfl⟩
                  · exact ⟨2, rfl⟩
                  · exact ⟨3, rfl⟩
                · have hzW : z ∈ W := mem_sdiff.mpr ⟨hz, hzH⟩
                  rw [hW1, mem_singleton] at hzW
                  exact ⟨1, hzW.symm⟩
              · rintro ⟨i, rfl⟩
                fin_cases i <;> simp only [f] <;> assumption
            have hna_up' : ¬ G.Adj u₂ p' := hno_u2W p' hp'W
            have hcore : IsCore G w 1 .diamond U f := by
              refine ⟨by decide, hf_inj, hU_img, fun i j => ?_⟩
              fin_cases i <;> fin_cases j <;> simp only [f, CoreKind.adj]
              all_goals first
                | exact ⟨iff_of_false (G.loopless.irrefl _) (by decide), fun h => absurd h (by decide)⟩
                | exact ⟨iff_of_false hna_up' (by decide), fun h => absurd h (by decide)⟩
                | exact ⟨iff_of_false (fun h => hna_up' h.symm) (by decide), fun h => absurd h (by decide)⟩
                | exact ⟨iff_of_true hup (by decide), fun _ => by rw [hwup]; rfl⟩
                | exact ⟨iff_of_true hup.symm (by decide), fun _ => by rw [Sym2.eq_swap, hwup]; rfl⟩
                | exact ⟨iff_of_true huq (by decide), fun _ => by rw [hwuq]; rfl⟩
                | exact ⟨iff_of_true huq.symm (by decide), fun _ => by rw [Sym2.eq_swap, hwuq]; rfl⟩
                | exact ⟨iff_of_true hpp'.symm (by decide), fun _ => by rw [ha1]; rfl⟩
                | exact ⟨iff_of_true hpp' (by decide), fun _ => by rw [Sym2.eq_swap, ha1]; rfl⟩
                | exact ⟨iff_of_true hqq'.symm (by decide), fun _ => by rw [← hweq, ha1]; rfl⟩
                | exact ⟨iff_of_true hqq' (by decide), fun _ => by rw [Sym2.eq_swap, ← hweq, ha1]; rfl⟩
                | exact ⟨iff_of_true hadj (by decide), fun _ => by rw [hwpq0]; rfl⟩
                | exact ⟨iff_of_true hadj.symm (by decide), fun _ => by rw [Sym2.eq_swap, hwpq0]; rfl⟩
            exact ⟨1, .diamond, U, f, [], hcore, List.nodup_nil, fun _ h => (List.not_mem_nil h).elim,
              by simp, fun _ hx _ hy hnot => by rcases hnot with h | h <;> exact (h (by assumption)).elim⟩
          · exfalso -- 4-cycle u2-p-p'-q has weight 1+2+2+1 = 0!
            let p_pq : G.Walk p q := Walk.cons hpp' (Walk.cons hqq'.symm .nil)
            have hp_pq : p_pq.IsPath := by rw [Walk.isPath_def]; simp [p_pq, hp'p.symm, hpq, hp'q]
            have hcyc := isCycle_cons_append_edge hpq hup huq.symm hp_pq (by simp [p_pq, hpu2.symm, hpu2_p'.symm, hqu2.symm])
            apply hno u₂ _ hcyc
            rw [walkWeight_cons, walkWeight_append, walkWeight_cons, walkWeight_cons, walkWeight_cons,
              walkWeight_nil, walkWeight_nil, add_zero, add_zero,
              Sym2.eq_swap (a := p) (b := p'), Sym2.eq_swap (a := q) (b := u₂), hwup, hwuq, ← hweq, ha2]; decide
        · -- w(p',p) != w(p',q) -> ConfigC2 on (p', u2)
          left; right; right; left
          refine ⟨p', hp'U, u₂, hu2, hpu2_p', by omega, by omega,
            Walk.cons hpp'.symm (Walk.cons hup.symm .nil), Walk.cons hqq'.symm (Walk.cons huq.symm .nil),
            ?_, ?_, ?_, ?_, ?_⟩
          · rw [Walk.isPath_def]; simp [hp'p, hpu2_p', hpu2]
          · exact inSet_cons hp'U (inSet_cons hpU (inSet_nil hu2))
          · rw [Walk.isPath_def]; simp [hp'q, hpu2_p', hqu2]
          · exact inSet_cons hp'U (inSet_cons hqU (inSet_nil hu2))
          · simp only [walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := p) (b := u₂),
              Sym2.eq_swap (a := q) (b := u₂), hwup, hwuq]
            exact fun h => hweq (add_right_cancel h)
      · exact (hwpq_ne1 hwpq1).elim
      · -- w(p,q) = 2 -> p'-p-u2 (wt a+1) vs p'-p-q-u2 (wt a+2+1 = a) -> ConfigC2 on (p', u2)!
        left; right; right; left
        refine ⟨p', hp'U, u₂, hu2, hpu2_p', by omega, by omega,
          Walk.cons hpp'.symm (Walk.cons hup.symm .nil),
          Walk.cons hpp'.symm (Walk.cons hadj (Walk.cons huq.symm .nil)),
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [Walk.isPath_def]; simp [hp'p, hpu2_p', hpu2]
        · exact inSet_cons hp'U (inSet_cons hpU (inSet_nil hu2))
        · rw [Walk.isPath_def]; simp [hp'p, hp'q, hpu2_p', hpq, hpu2, hqu2]
        · exact inSet_cons hp'U (inSet_cons hpU (inSet_cons hqU (inSet_nil hu2)))
        · simp only [walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := p) (b := u₂),
            Sym2.eq_swap (a := q) (b := u₂), hwup, hwuq, hwpq2]
          intro h
          have : (1 : ZMod 3) = 2 + 1 := add_left_cancel (by linear_combination h)
          revert this; decide
    · -- W != {p'} -> p' is a cut-vertex of U separating H from W \ {p'}, contradicting h2conn!
      exfalso
      have hssub : ({p'} : Finset (Fin n)) ⊂ W :=
        Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hp'W, fun h => hW1 h.symm⟩
      obtain ⟨z, hzW, hzp'⟩ := Finset.exists_of_ssubset hssub
      have hzp'_ne : z ≠ p' := fun h => hzp' (mem_singleton.mpr h)
      have hp'_notH : p' ∉ H := (mem_sdiff.mp hp'W).2
      have hcut := not_isConnSet_of_sep (G := G) (U := U.erase p') (S := H) (x := u₂) (y := z)
        (mem_erase.mpr ⟨fun h => hp'_notH (by simp [H, h]), hu2⟩) (by simp [H])
        (mem_erase.mpr ⟨hzp'_ne, hWsub hzW⟩) (mem_sdiff.mp hzW).2
        (fun a ha b hb hbnot had => by
          have hbW : b ∈ W := mem_sdiff.mpr ⟨mem_of_mem_erase hb, hbnot⟩
          have hbp' : b ≠ p' := ne_of_mem_erase hb
          simp only [H, mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact hno_u2W b hbW had
          · exact hbp' ((honly_pW b hbW).mp had)
          · exact hbp' ((honly_qW b hbW).mp had))
      exact hcut (h2conn p' (hWsub hp'W))
  · -- Subcase B: p' != q'!
    have hW_conn : IsConnSet G W := by
      let C₁ := compOf G W p'
      by_cases heq : C₁ = W
      · exact heq ▸ compOf_isConnSet hp'W
      · exfalso
        have hssub : C₁ ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨compOf_subset W p', heq⟩
        obtain ⟨z, hzW, hznot⟩ := Finset.exists_of_ssubset hssub
        by_cases hq'C1 : q' ∈ C₁
        · -- No edge between W \ C1 and H ∪ C1 -> U is disconnected!
          have hcut := not_isConnSet_of_sep (G := G) (U := U) (S := W \ C₁) (x := z) (y := u₂)
            (hWsub hzW) (mem_sdiff.mpr ⟨hzW, hznot⟩) hu2 (fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (by simp [H]))
            (fun a ha b hb hbnot had => by
              obtain ⟨haW, hanot⟩ := mem_sdiff.mp ha
              by_cases hbW : b ∈ W
              · have hbC1 : b ∈ C₁ := by by_contra h; exact hbnot (mem_sdiff.mpr ⟨hbW, h⟩)
                exact hanot (compOf_closed hbC1 haW had.symm)
              · have hbH : b ∈ H := by by_contra h; exact hbW (mem_sdiff.mpr ⟨hb, h⟩)
                simp only [H, mem_insert, mem_singleton] at hbH
                rcases hbH with rfl | rfl | rfl
                · exact hno_u2W a haW had.symm
                · have hap' : a = p' := (honly_pW a haW).mp had.symm
                  exact hanot (hap' ▸ mem_compOf_self hp'W)
                · have haq' : a = q' := (honly_qW a haW).mp had.symm
                  exact hanot (haq' ▸ hq'C1))
          have hU_conn : IsConnSet G U := by
            have h1 := h2conn u₂ hu2
            refine ⟨⟨u₂, hu2⟩, fun x hx y hy => ?_⟩
            by_cases hxu : x = u₂
            · subst x
              by_cases hyu : y = u₂
              · subst y; exact ⟨Walk.nil, Walk.IsPath.nil, inSet_nil hu2⟩
              · obtain ⟨r, hr, hir⟩ := h1.2 p hp y (mem_erase.mpr ⟨hyu, hy⟩)
                exact ⟨Walk.cons hup r, hr.cons (fun h => (notMem_erase u₂ U) (hir u₂ h)),
                  inSet_cons hu2 (inSet_mono (erase_subset _ _) hir)⟩
            · by_cases hyu : y = u₂
              · subst y
                obtain ⟨r, hr, hir⟩ := h1.2 x (mem_erase.mpr ⟨hxu, hx⟩) p hp
                exact exists_isPath_of_inSet (r.append (Walk.cons hup.symm .nil))
                  (inSet_append (inSet_mono (erase_subset _ _) hir) (inSet_cons hpU (inSet_nil hu2)))
              · obtain ⟨r, hr, hir⟩ := h1.2 x (mem_erase.mpr ⟨hxu, hx⟩) y (mem_erase.mpr ⟨hyu, hy⟩)
                exact ⟨r, hr, inSet_mono (erase_subset _ _) hir⟩
          exact hcut hU_conn
        · -- q' ∉ C1 -> p is a cut-vertex of U separating C1 from U.erase p \ C1!
          have hp'_notp : p' ≠ p := fun h => (mem_sdiff.mp hp'W).2 (by simp [H, h])
          have hcut := not_isConnSet_of_sep (G := G) (U := U.erase p) (S := C₁) (x := p') (y := u₂)
            (mem_erase.mpr ⟨hp'_notp, hWsub hp'W⟩) (mem_compOf_self hp'W)
            (mem_erase.mpr ⟨hpu2.symm, hu2⟩) (fun h => (mem_sdiff.mp (compOf_subset W p' h)).2 (by simp [H]))
            (fun a ha b hb hbnot had => by
              have haW : a ∈ W := compOf_subset W p' ha
              by_cases hbW : b ∈ W
              · exact compOf_no_edge_out ha hbW hbnot had
              · have hbH : b ∈ H := by by_contra h; exact hbW (mem_sdiff.mpr ⟨mem_of_mem_erase hb, h⟩)
                simp only [H, mem_insert, mem_singleton] at hbH
                rcases hbH with rfl | rfl | rfl
                · exact hno_u2W a haW had.symm
                · exact (ne_of_mem_erase hb) rfl
                · have haq' : a = q' := (honly_qW a haW).mp had.symm
                  exact hq'C1 (haq' ▸ ha))
          exact hcut (h2conn p hpU)
    -- Degree relation on W: degU G U z = degU G W z + [z = p'] + [z = q']
    have hdegW : ∀ z ∈ W, degU G U z = degU G W z + (if z = p' then 1 else 0) + (if z = q' then 1 else 0) := by
      intro z hzW
      have heq : U.filter (G.Adj z) = (W.filter (G.Adj z)) ∪ (H.filter (G.Adj z)) := by
        ext y; simp only [mem_filter, mem_union, W, mem_sdiff]
        constructor
        · rintro ⟨hy, had⟩
          by_cases hyH : y ∈ H
          · exact Or.inr ⟨hyH, had⟩
          · exact Or.inl ⟨⟨hy, hyH⟩, had⟩
        · rintro (⟨⟨hy, _⟩, had⟩ | ⟨hyH, had⟩)
          · exact ⟨hy, had⟩
          · exact ⟨hHsub hyH, had⟩
      have hdj : Disjoint (W.filter (G.Adj z)) (H.filter (G.Adj z)) :=
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisHW.symm
      unfold degU; rw [heq, card_union_of_disjoint hdj]
      have hHcard_z : (H.filter (G.Adj z)).card = (if z = p' then 1 else 0) + (if z = q' then 1 else 0) := by
        by_cases hzp : z = p'
        · subst z
          rw [if_pos rfl, if_neg hp'q', add_zero]
          have hsing : H.filter (G.Adj p') = {p} := by
            ext y; simp only [mem_filter, mem_singleton, H, mem_insert]
            constructor
            · rintro ⟨rfl | rfl | rfl, had⟩
              · exact (hno_u2W p' hzW had.symm).elim
              · rfl
              · exact (hp'q' ((honly_qW p' hzW).mp had.symm)).elim
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hpp'.symm⟩
          rw [hsing, card_singleton]
        · by_cases hzq : z = q'
          · subst z
            rw [if_neg hzp, if_pos rfl, zero_add]
            have hsing : H.filter (G.Adj q') = {q} := by
              ext y; simp only [mem_filter, mem_singleton, H, mem_insert]
              constructor
              · rintro ⟨rfl | rfl | rfl, had⟩
                · exact (hno_u2W q' hzW had.symm).elim
                · exact (hzp ((honly_pW q' hzW).mp had.symm)).elim
                · rfl
              · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hqq'.symm⟩
            rw [hsing, card_singleton]
          · rw [if_neg hzp, if_neg hzq, add_zero]
            have hemp : H.filter (G.Adj z) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro y hy
              obtain ⟨hyH, had⟩ := mem_filter.mp hy
              simp only [H, mem_insert, mem_singleton] at hyH
              rcases hyH with rfl | rfl | rfl
              · exact hno_u2W z hzW had.symm
              · exact hzp ((honly_pW z hzW).mp had.symm)
              · exact hzq ((honly_qW z hzW).mp had.symm)
            rw [hemp, card_empty]
      rw [hHcard_z, add_assoc]
    have hmW_ge : ∀ z ∈ W, defM G W z ≤ defM G U z + (if z = p' then 1 else 0) + (if z = q' then 1 else 0) := by
      intro z hz; have hd := hdegW z hz; unfold defM; split_ifs at hd ⊢ <;> omega
    have hmW_eq : ∀ z ∈ W, z ≠ p' → z ≠ q' → defM G U z = defM G W z := by
      intro z hz h1 h2; have hd := hdegW z hz; rw [if_neg h1, if_neg h2] at hd; unfold defM; omega
    -- Helpful 2-paths inside H
    have htpH_pq_w0 : w s(p, q) = 0 → TwoPath G w H p q := fun hw0 => by
      refine ⟨Walk.cons hadj .nil, Walk.cons hup.symm (Walk.cons huq .nil),
        by simp [hadj.ne], inSet_cons (by simp [H]) (inSet_nil (by simp [H])),
        by rw [Walk.isPath_def]; simp [hpu2, hpq, hqu2.symm],
        inSet_cons (by simp [H]) (inSet_cons (by simp [H]) (inSet_nil (by simp [H]))), ?_⟩
      simp [walkWeight_cons, walkWeight_nil, Sym2.eq_swap, hw0, hwup, hwuq]; decide
    have htpH_u2p_w2 : w s(p, q) = 2 → TwoPath G w H u₂ p := fun hw2 => by
      refine ⟨Walk.cons hup .nil, Walk.cons huq (Walk.cons hadj.symm .nil),
        by simp [hup.ne], inSet_cons (by simp [H]) (inSet_nil (by simp [H])),
        by rw [Walk.isPath_def]; simp [hqu2.symm, hpu2.symm, hpq.symm],
        inSet_cons (by simp [H]) (inSet_cons (by simp [H]) (inSet_nil (by simp [H]))), ?_⟩
      simp [walkWeight_cons, walkWeight_nil, Sym2.eq_swap, hw2, hwup, hwuq]; decide
    have htpH_u2q_w2 : w s(p, q) = 2 → TwoPath G w H u₂ q := fun hw2 => by
      refine ⟨Walk.cons huq .nil, Walk.cons hup (Walk.cons hadj .nil),
        by simp [huq.ne], inSet_cons (by simp [H]) (inSet_nil (by simp [H])),
        by rw [Walk.isPath_def]; simp [hpu2.symm, hqu2.symm, hpq],
        inSet_cons (by simp [H]) (inSet_cons (by simp [H]) (inSet_nil (by simp [H]))), ?_⟩
      simp [walkWeight_cons, walkWeight_nil, hw2, hwup, hwuq]; decide
    -- Apply IH to W!
    rcases ih W hWlt hW_conn with
        (hAw | hBw | hC2w | hC3w) | ⟨cw, ck, Vcore, f, tail, hcore, hnd, hdis, hW_eq, hedg⟩
    · -- ConfigA on W: impossible (degU >= 2 on U, at most 1 edge to H since p' != q')
      exfalso
      obtain ⟨x, hxW, h4⟩ := hAw
      have hd := hdegW x hxW
      have h2 := hmin2 x (hWsub hxW)
      unfold defM at h4
      by_cases hxp : x = p'
      · rw [if_pos hxp, if_neg (hxp ▸ hp'q')] at hd; omega
      · by_cases hxq : x = q'
        · rw [if_neg hxp, if_pos hxq] at hd; omega
        · rw [if_neg hxp, if_neg hxq] at hd; omega
    · -- ConfigB on W -> {x, y} = {p', q'} with defM G U p' = defM G U q' = 2 -> triad_lemma on (u2, p', q')!
      obtain ⟨x, hxW, y, hyW, hxy, h3x, h3y⟩ := hBw
      have hmem_pq : ∀ z ∈ W, 3 ≤ defM G W z → (z = p' ∨ z = q') ∧ 2 ≤ defM G U z := by
        intro z hzW h3
        have hd := hdegW z hzW
        have h2 := hmin2 z (hWsub hzW)
        unfold defM at h3 ⊢
        by_cases hzp : z = p'
        · rw [if_pos hzp, if_neg (hzp ▸ hp'q')] at hd; exact ⟨Or.inl hzp, by omega⟩
        · by_cases hzq : z = q'
          · rw [if_neg hzp, if_pos hzq] at hd; exact ⟨Or.inr hzq, by omega⟩
          · rw [if_neg hzp, if_neg hzq] at hd; omega
      obtain ⟨hxpq, hmx2⟩ := hmem_pq x hxW h3x
      obtain ⟨hypq, hmy2⟩ := hmem_pq y hyW h3y
      have hmp'2 : 2 ≤ defM G U p' := by
        rcases hxpq with rfl | rfl
        · exact hmx2
        · rcases hypq with rfl | rfl
          · exact hmy2
          · exact (hxy rfl).elim
      have hmq'2 : 2 ≤ defM G U q' := by
        rcases hxpq with rfl | rfl
        · rcases hypq with rfl | rfl
          · exact (hxy rfl).elim
          · exact hmy2
        · exact hmx2
      obtain ⟨r, hr_path, hr_in⟩ := hW_conn.2 p' hp'W q' hq'W
      have hp'_notH : p' ∉ H := (mem_sdiff.mp hp'W).2
      have hq'_notH : q' ∉ H := (mem_sdiff.mp hq'W).2
      let p1 : G.Walk u₂ p' := Walk.cons hup (Walk.cons hpp' .nil)
      let p3 : G.Walk q' u₂ := Walk.cons hqq'.symm (Walk.cons huq.symm .nil)
      have hp'u2 : u₂ ≠ p' := fun h => hp'_notH (by simp [H, h])
      have hp'p : p ≠ p' := fun h => hp'_notH (by simp [H, h])
      have hq'u2 : q' ≠ u₂ := fun h => hq'_notH (by simp [H, h])
      have hq'q : q' ≠ q := fun h => hq'_notH (by simp [H, h])
      have hp1 : p1.IsPath := by rw [Walk.isPath_def]; simp [p1, hpu2.symm, hp'u2, hp'p]
      have hp3 : p3.IsPath := by rw [Walk.isPath_def]; simp [p3, hqu2, hq'u2, hq'q]
      left; right; right; left
      refine triad_lemma hno hu2 (hWsub hp'W) (hWsub hq'W)
        (fun h => hp'_notH (by simp [H, h])) hp'q' (fun h => hq'_notH (by simp [H, h]))
        (by omega) hmp'2 hmq'2 p1 r p3 hp1 hr_path hp3
        (inSet_cons hu2 (inSet_cons hpU (inSet_nil (hWsub hp'W))))
        (inSet_mono hWsub hr_in)
        (inSet_cons (hWsub hq'W) (inSet_cons hqU (inSet_nil hu2))) ?_ ?_ ?_
      · intro z hz1 hz2
        simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz1
        rcases hz1 with rfl | rfl | rfl
        · exact ((mem_sdiff.mp (hr_in _ hz2)).2 (by simp [H])).elim
        · exact ((mem_sdiff.mp (hr_in _ hz2)).2 (by simp [H])).elim
        · rfl
      · intro z hz1 hz2
        simp only [p3, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
        rcases hz2 with rfl | rfl | rfl
        · rfl
        · exact ((mem_sdiff.mp (hr_in _ hz1)).2 (by simp [H])).elim
        · exact ((mem_sdiff.mp (hr_in _ hz1)).2 (by simp [H])).elim
      · intro z hz1 hz2
        simp only [p1, p3, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
        rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
        · exact (hq'_notH (by simp [H, h])).elim
        · exact (hq'_notH (by simp [H, h])).elim
        · exact (hp'q' h.symm).elim
        · exact (hqu2 h).elim
        · exact (hpq h.symm).elim
        · exact (hp'_notH (by simp [H, h])).elim
        · rfl
        · exact (hpu2 h.symm).elim
        · exact (hp'_notH (by simp [H, h])).elim
    · -- ConfigC2 on W!
      obtain ⟨x, hxW, y, hyW, hxy, h2x, h2y, htpW⟩ := hC2w
      have hmx1 : 1 ≤ defM G U x := by
        have hd := hdegW x hxW; unfold defM at h2x ⊢
        by_cases hxp : x = p'
        · rw [if_pos hxp, if_neg (hxp ▸ hp'q')] at hd; omega
        · by_cases hxq : x = q'
          · rw [if_neg hxp, if_pos hxq] at hd; omega
          · rw [if_neg hxp, if_neg hxq] at hd; omega
      have hmy1 : 1 ≤ defM G U y := by
        have hd := hdegW y hyW; unfold defM at h2y ⊢
        by_cases hyp : y = p'
        · rw [if_pos hyp, if_neg (hyp ▸ hp'q')] at hd; omega
        · by_cases hyq : y = q'
          · rw [if_neg hyp, if_pos hyq] at hd; omega
          · rw [if_neg hyp, if_neg hyq] at hd; omega
      by_cases h2xU : 2 ≤ defM G U x
      · by_cases h2yU : 2 ≤ defM G U y
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨x, hWsub hxW, y, hWsub hyW, hxy, h2xU, h2yU,
            twoPath_mono hWsub htpW⟩)))
        · -- y ∈ {p', q'} and x has defM G U x >= 2 -> extend u2 ~> y ~> x -> ConfigC2!
          have hy_pq : y = p' ∨ y = q' := by
            by_contra hnot; push Not at hnot
            rw [← hmW_eq y hyW hnot.1 hnot.2] at h2y; exact h2yU h2y
          left; right; right; left
          have hxu2 : u₂ ≠ x := fun h => (mem_sdiff.mp hxW).2 (by simp [H, h])
          refine ⟨u₂, hu2, x, hWsub hxW, hxu2, by omega, h2xU, ?_⟩
          rcases hy_pq with hy_eq | hy_eq
          · subst y
            let p_u2p' : G.Walk u₂ p' := Walk.cons hup (Walk.cons hpp' .nil)
            have hu2p' : u₂ ≠ p' := fun h => (mem_sdiff.mp hp'W).2 (by simp [H, h])
            have hp_p : p_u2p'.IsPath := by rw [Walk.isPath_def]; simp [p_u2p', hpu2.symm, hu2p', hpp'.ne]
            refine twoPath_append_path (A := insert p' H) (B := W)
              (insert_subset (hWsub hp'W) hHsub) hWsub
              (fun z hz1 hz2 => (mem_insert.mp hz1).elim id (fun hzH => (Finset.disjoint_left.mp hdisHW hzH hz2).elim))
              p_u2p' hp_p (inSet_cons (by simp [H]) (inSet_cons (by simp [H]) (inSet_nil (mem_insert_self _ _))))
              (twoPath_symm htpW)
          · subst y
            let p_u2q' : G.Walk u₂ q' := Walk.cons huq (Walk.cons hqq' .nil)
            have hu2q' : u₂ ≠ q' := fun h => (mem_sdiff.mp hq'W).2 (by simp [H, h])
            have hp_q : p_u2q'.IsPath := by rw [Walk.isPath_def]; simp [p_u2q', hqu2.symm, hu2q', hqq'.ne]
            refine twoPath_append_path (A := insert q' H) (B := W)
              (insert_subset (hWsub hq'W) hHsub) hWsub
              (fun z hz1 hz2 => (mem_insert.mp hz1).elim id (fun hzH => (Finset.disjoint_left.mp hdisHW hzH hz2).elim))
              p_u2q' hp_q (inSet_cons (by simp [H]) (inSet_cons (by simp [H]) (inSet_nil (mem_insert_self _ _))))
              (twoPath_symm htpW)
      · have hx_pq : x = p' ∨ x = q' := by
          by_contra hnot; push Not at hnot
          rw [← hmW_eq x hxW hnot.1 hnot.2] at h2x; exact h2xU h2x
        by_cases h2yU : 2 ≤ defM G U y
        · left; right; right; left
          have hyu2 : u₂ ≠ y := fun h => (mem_sdiff.mp hyW).2 (by simp [H, h])
          refine ⟨u₂, hu2, y, hWsub hyW, hyu2, by omega, h2yU, ?_⟩
          rcases hx_pq with hx_eq | hx_eq
          · subst x
            let p_u2p' : G.Walk u₂ p' := Walk.cons hup (Walk.cons hpp' .nil)
            have hu2p' : u₂ ≠ p' := fun h => (mem_sdiff.mp hp'W).2 (by simp [H, h])
            have hp_p : p_u2p'.IsPath := by rw [Walk.isPath_def]; simp [p_u2p', hpu2.symm, hu2p', hpp'.ne]
            refine twoPath_append_path (A := insert p' H) (B := W)
              (insert_subset (hWsub hp'W) hHsub) hWsub
              (fun z hz1 hz2 => (mem_insert.mp hz1).elim id (fun hzH => (Finset.disjoint_left.mp hdisHW hzH hz2).elim))
              p_u2p' hp_p (inSet_cons (by simp [H]) (inSet_cons (by simp [H]) (inSet_nil (mem_insert_self _ _))))
              htpW
          · subst x
            let p_u2q' : G.Walk u₂ q' := Walk.cons huq (Walk.cons hqq' .nil)
            have hu2q' : u₂ ≠ q' := fun h => (mem_sdiff.mp hq'W).2 (by simp [H, h])
            have hp_q : p_u2q'.IsPath := by rw [Walk.isPath_def]; simp [p_u2q', hqu2.symm, hu2q', hqq'.ne]
            refine twoPath_append_path (A := insert q' H) (B := W)
              (insert_subset (hWsub hq'W) hHsub) hWsub
              (fun z hz1 hz2 => (mem_insert.mp hz1).elim id (fun hzH => (Finset.disjoint_left.mp hdisHW hzH hz2).elim))
              p_u2q' hp_q (inSet_cons (by simp [H]) (inSet_cons (by simp [H]) (inSet_nil (mem_insert_self _ _))))
              htpW
        · -- Both x, y ∈ {p', q'}, so {x, y} = {p', q'} and TwoPath W p' q'!
          have hy_pq : y = p' ∨ y = q' := by
            by_contra hnot; push Not at hnot
            rw [← hmW_eq y hyW hnot.1 hnot.2] at h2y; exact h2yU h2y
          have htp_pq' : TwoPath G w W p' q' := by
            rcases hx_pq with rfl | rfl <;> rcases hy_pq with rfl | rfl
            · exact (hxy rfl).elim
            · exact htpW
            · exact twoPath_symm htpW
            · exact (hxy rfl).elim
          have hmq'1 : 1 ≤ defM G U q' := by
            rcases hx_pq with rfl | rfl
            · rcases hy_pq with rfl | rfl
              · exact (hxy rfl).elim
              · exact hmy1
            · exact hmx1
          rcases zmod3_cases (w s(p, q)) with hw0 | hw1 | hw2
          · exact (disjoint_twoPath_zeroCycle hno hdisHW (by simp [H]) (by simp [H]) hp'W hq'W hpq hp'q'
              hpp' hqq' (htpH_pq_w0 hw0) htp_pq').elim
          · exact (hwpq_ne1 hw1).elim
          · exact Or.inl (Or.inr (Or.inr (Or.inr (glue_disjoint_edge_C3 hHsub hWsub hdisHW
              (by simp [H]) (by simp [H]) hp'W hq'W (by omega) hmq'1 hpp' (htpH_u2p_w2 hw2) htp_pq'))))
    · -- ConfigC3 on W!
      obtain ⟨x, hxW, y, hyW, hxy, h1x, h1y, htpW⟩ := hC3w
      by_cases h1xU : 1 ≤ defM G U x
      · by_cases h1yU : 1 ≤ defM G U y
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨x, hWsub hxW, y, hWsub hyW, hxy, h1xU, h1yU,
            threePath_mono hWsub htpW⟩)))
        · have hy_pq : y = p' ∨ y = q' := by
            by_contra hnot; push Not at hnot
            rw [← hmW_eq y hyW hnot.1 hnot.2] at h1y; exact h1yU h1y
          left; right; right; right
          have hxu2 : u₂ ≠ x := fun h => (mem_sdiff.mp hxW).2 (by simp [H, h])
          refine ⟨u₂, hu2, x, hWsub hxW, hxu2, by omega, h1xU, fun t => ?_⟩
          rcases hy_pq with rfl | rfl
          · obtain ⟨r, hr, hir, hwt⟩ := (threePath_symm htpW) (t - w s(u₂, p) - w s(p, y))
            have hp_not_r : p ∉ r.support := fun h => (mem_sdiff.mp (hir p h)).2 (by simp [H])
            have hu2_not_r : u₂ ∉ (Walk.cons hpp' r).support := by
              rw [Walk.support_cons, List.mem_cons]; push Not
              exact ⟨hpu2.symm, fun h => (mem_sdiff.mp (hir u₂ h)).2 (by simp [H])⟩
            refine ⟨Walk.cons hup (Walk.cons hpp' r), (hr.cons hp_not_r).cons hu2_not_r,
              inSet_cons hu2 (inSet_cons hpU (inSet_mono hWsub hir)), ?_⟩
            rw [walkWeight_cons, walkWeight_cons, hwt]; ring
          · obtain ⟨r, hr, hir, hwt⟩ := (threePath_symm htpW) (t - w s(u₂, q) - w s(q, y))
            have hq_not_r : q ∉ r.support := fun h => (mem_sdiff.mp (hir q h)).2 (by simp [H])
            have hu2_not_r : u₂ ∉ (Walk.cons hqq' r).support := by
              rw [Walk.support_cons, List.mem_cons]; push Not
              exact ⟨hqu2.symm, fun h => (mem_sdiff.mp (hir u₂ h)).2 (by simp [H])⟩
            refine ⟨Walk.cons huq (Walk.cons hqq' r), (hr.cons hq_not_r).cons hu2_not_r,
              inSet_cons hu2 (inSet_cons hqU (inSet_mono hWsub hir)), ?_⟩
            rw [walkWeight_cons, walkWeight_cons, hwt]; ring
      · have hx_pq : x = p' ∨ x = q' := by
          by_contra hnot; push Not at hnot
          rw [← hmW_eq x hxW hnot.1 hnot.2] at h1x; exact h1xU h1x
        by_cases h1yU : 1 ≤ defM G U y
        · left; right; right; right
          have hyu2 : u₂ ≠ y := fun h => (mem_sdiff.mp hyW).2 (by simp [H, h])
          refine ⟨u₂, hu2, y, hWsub hyW, hyu2, by omega, h1yU, fun t => ?_⟩
          rcases hx_pq with rfl | rfl
          · obtain ⟨r, hr, hir, hwt⟩ := htpW (t - w s(u₂, p) - w s(p, x))
            have hp_not_r : p ∉ r.support := fun h => (mem_sdiff.mp (hir p h)).2 (by simp [H])
            have hu2_not_r : u₂ ∉ (Walk.cons hpp' r).support := by
              rw [Walk.support_cons, List.mem_cons]; push Not
              exact ⟨hpu2.symm, fun h => (mem_sdiff.mp (hir u₂ h)).2 (by simp [H])⟩
            refine ⟨Walk.cons hup (Walk.cons hpp' r), (hr.cons hp_not_r).cons hu2_not_r,
              inSet_cons hu2 (inSet_cons hpU (inSet_mono hWsub hir)), ?_⟩
            rw [walkWeight_cons, walkWeight_cons, hwt]; ring
          · obtain ⟨r, hr, hir, hwt⟩ := htpW (t - w s(u₂, q) - w s(q, x))
            have hq_not_r : q ∉ r.support := fun h => (mem_sdiff.mp (hir q h)).2 (by simp [H])
            have hu2_not_r : u₂ ∉ (Walk.cons hqq' r).support := by
              rw [Walk.support_cons, List.mem_cons]; push Not
              exact ⟨hqu2.symm, fun h => (mem_sdiff.mp (hir u₂ h)).2 (by simp [H])⟩
            refine ⟨Walk.cons huq (Walk.cons hqq' r), (hr.cons hq_not_r).cons hu2_not_r,
              inSet_cons hu2 (inSet_cons hqU (inSet_mono hWsub hir)), ?_⟩
            rw [walkWeight_cons, walkWeight_cons, hwt]; ring
        · -- Both x, y ∈ {p', q'} -> ThreePath W p' q' -> zero cycle p-p'~r~q'-q-p!
          exfalso
          have hy_pq : y = p' ∨ y = q' := by
            by_contra hnot; push Not at hnot
            rw [← hmW_eq y hyW hnot.1 hnot.2] at h1y; exact h1yU h1y
          have htp_pq' : ThreePath G w W p' q' := by
            rcases hx_pq with rfl | rfl <;> rcases hy_pq with rfl | rfl
            · exact (hxy rfl).elim
            · exact htpW
            · exact threePath_symm htpW
            · exact (hxy rfl).elim
          obtain ⟨r, hr, hir, hwt⟩ := htp_pq' (-(w s(p, p') + w s(q', q) + w s(q, p)))
          have hp_not_r : p ∉ r.support := fun h => (mem_sdiff.mp (hir p h)).2 (by simp [H])
          have hq_not_r : q ∉ r.support := fun h => (mem_sdiff.mp (hir q h)).2 (by simp [H])
          let q_path : G.Walk p q := Walk.cons hpp' (r.append (Walk.cons hqq'.symm .nil))
          have hq_is : q_path.IsPath := by
            have h1 : (r.append (Walk.cons hqq'.symm .nil)).IsPath :=
              isPath_append_of_inter hr (by simp [hqq'.ne.symm]) (fun z hz1 hz2 => by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
                rcases hz2 with rfl | rfl
                · rfl
                · exact (hq_not_r hz1).elim)
            refine h1.cons (fun h => ?_)
            rcases mem_support_append_iff'.mp h with h' | h'
            · exact hp_not_r h'
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h'
              rcases h' with rfl | rfl
              · exact (mem_sdiff.mp hq'W).2 (by simp [H])
              · exact hpq rfl
          have hlen : 2 ≤ q_path.length := by
            simp only [q_path, Walk.length_cons, Walk.length_append, Walk.length_nil]; omega
          have hcyc := isCycle_of_two_paths hq_is (by simp [hadj.ne.symm] : (Walk.cons hadj.symm .nil).IsPath)
            (fun z _ hz2 => by
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
              exact hz2.elim (fun h => Or.inr h) (fun h => Or.inl h))
            (Or.inl hlen)
          apply hno p (q_path.append (Walk.cons hadj.symm .nil)) hcyc
          simp only [q_path, walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero, hwt]
          ring
    · -- ConfigCorePendant on W!
      cases tail with
      | nil =>
        have hWV : W = Vcore := by simpa using hW_eq
        subst hWV
        obtain ⟨ip', _, hip'⟩ := mem_image.mp (hcore.2.2.1 ▸ hp'W)
        obtain ⟨iq', _, hiq'⟩ := mem_image.mp (hcore.2.2.1 ▸ hq'W)
        have hipq' : ip' ≠ iq' := fun h => hp'q' (hip'.symm.trans (congrArg f h |>.trans hiq'))
        rcases zmod3_cases (w s(p, q)) with hw0 | hw1 | hw2
        · -- w(p,q) = 0: if TwoPath Vcore p' q' -> zero cycle; else diamond {0,1} -> close_deg2_tri_diamond_w0!
          by_cases hd01 : ck = .diamond ∧ ((ip'.val = 0 ∧ iq'.val = 1) ∨ (ip'.val = 1 ∧ iq'.val = 0))
          · obtain ⟨rfl, h01 | h10⟩ := hd01
            · have hi0 : ip' = 0 := Fin.ext h01.1
              have hi1 : iq' = 1 := Fin.ext h01.2
              subst hi0 hi1
              have hm_c : ∀ i : Fin 4, 1 ≤ defM G U (f i) := fun i => by
                have hd := hdegW (f i) (isCore_mem hcore i)
                have hc := isCore_degU hcore i
                unfold defM; rw [hd, hc]
                fin_cases i <;> simp [CoreKind.deg, degDiamond, ← hip', ← hiq', hcore.2.1.eq_iff]
              exact Or.inl (close_deg2_tri_diamond_w0 hno hcore hWsub hpU hqU hu2
                (fun h => (mem_sdiff.mp h).2 (by simp [H]))
                (fun h => (mem_sdiff.mp h).2 (by simp [H]))
                (fun h => (mem_sdiff.mp h).2 (by simp [H]))
                hpq hpu2 hqu2 (fun _ h => (Finset.notMem_empty _ h).elim)
                (Walk.cons (hip' ▸ hpp'.symm) .nil) (by simp [(hip' ▸ hpp'.symm).ne])
                (inSet_cons (hWsub (isCore_mem hcore 0)) (inSet_nil hpU))
                (fun z hz h1 h2 => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz; exact hz.elim (fun e => (h1 e).elim) (fun e => (h2 e).elim))
                (hiq' ▸ hqq'.symm) hadj hw0 hup huq hwup hwuq
                (hm_c 0) (hm_c 1) (hm_c 2) (hm_c 3) (by omega) (by omega) (by omega))
            · -- Swap p <-> q (symmetric!)
              have hi1 : ip' = 1 := Fin.ext h10.1
              have hi0 : iq' = 0 := Fin.ext h10.2
              subst hi1 hi0
              have hm_c : ∀ i : Fin 4, 1 ≤ defM G U (f i) := fun i => by
                have hd := hdegW (f i) (isCore_mem hcore i)
                have hc := isCore_degU hcore i
                unfold defM; rw [hd, hc]
                fin_cases i <;> simp [CoreKind.deg, degDiamond, ← hip', ← hiq', hcore.2.1.eq_iff]
              exact Or.inl (close_deg2_tri_diamond_w0 hno hcore hWsub hqU hpU hu2
                (fun h => (mem_sdiff.mp h).2 (by simp [H]))
                (fun h => (mem_sdiff.mp h).2 (by simp [H]))
                (fun h => (mem_sdiff.mp h).2 (by simp [H]))
                hpq.symm hqu2 hpu2 (fun _ h => (Finset.notMem_empty _ h).elim)
                (Walk.cons (hiq' ▸ hqq'.symm) .nil) (by simp [(hiq' ▸ hqq'.symm).ne])
                (inSet_cons (hWsub (isCore_mem hcore 0)) (inSet_nil hqU))
                (fun z hz h1 h2 => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz; exact hz.elim (fun e => (h1 e).elim) (fun e => (h2 e).elim))
                (hip' ▸ hpp'.symm) hadj.symm (by rw [Sym2.eq_swap]; exact hw0) huq hup hwuq hwup
                (hm_c 0) (hm_c 1) (hm_c 2) (hm_c 3) (by omega) (by omega) (by omega))
          · have htpV := core_pair_twoPath hcore hipq' hd01
            rw [hip', hiq'] at htpV
            exact (disjoint_twoPath_zeroCycle hno hdisHW (by simp [H]) (by simp [H]) hp'W hq'W hpq hp'q'
              hpp' hqq' (htpH_pq_w0 hw0) htpV).elim
        · exact (hwpq_ne1 hw1).elim
        · -- w(p,q) = 2: pick k ∈ Fin ck.size \ {ip', iq'} with TwoPath Vcore (f ip') (f k) -> glue_disjoint_edge_C3!
          have hex_k : ∃ k : Fin ck.size, k ≠ ip' ∧ k ≠ iq' ∧
              ¬ (ck = .diamond ∧ ((ip'.val = 0 ∧ k.val = 1) ∨ (ip'.val = 1 ∧ k.val = 0))) := by
            cases ck <;> fin_cases ip' <;> fin_cases iq' <;> decide
          obtain ⟨k, hkip, hkiq, hknd⟩ := hex_k
          have htpV := core_pair_twoPath hcore hkip.symm hknd
          rw [hip'] at htpV
          have hmk : 1 ≤ defM G U (f k) := by
            have hd := hdegW (f k) (isCore_mem hcore k)
            have hc := isCore_degU hcore k
            have hne1 : f k ≠ p' := fun h => hkip (hcore.2.1 (h.trans hip'.symm))
            have hne2 : f k ≠ q' := fun h => hkiq (hcore.2.1 (h.trans hiq'.symm))
            rw [if_neg hne1, if_neg hne2] at hd
            have hle3 : ck.deg k.val ≤ 3 := by cases ck <;> fin_cases k <;> decide
            unfold defM; omega
          exact Or.inl (Or.inr (Or.inr (Or.inr (glue_disjoint_edge_C3 hHsub hWsub hdisHW
            (by simp [H]) (by simp [H]) hp'W (isCore_mem hcore k) (by omega) hmk hpp' (htpH_u2p_w2 hw2) htpV))))
      | cons t1 rest =>
        -- tail != []: pL has deg_W = 1, so by hmin2, pL ∈ {p', q'}!
        obtain ⟨pre, pL, htail⟩ := list_split_last (t1 :: rest) (List.cons_ne_nil _ _)
        rw [htail] at hnd hdis hW_eq hedg
        have hpL_t : pL ∈ pre ++ [pL] := by simp
        have hpL_W : pL ∈ W := hW_eq ▸ mem_union_right _ (List.mem_toFinset.mpr hpL_t)
        have hd_pL_W : degU G W pL = 1 := corePendant_degU_last hcore hnd hdis hW_eq hedg
        have hpL_pq : pL = p' ∨ pL = q' := by
          by_contra hnot; push Not at hnot
          have hd := hdegW pL hpL_W
          rw [if_neg hnot.1, if_neg hnot.2, hd_pL_W] at hd
          have := hmin2 pL (hWsub hpL_W); omega
        obtain ⟨ptail, hpt_path, hpt_in, hpt_sup⟩ :=
          corePendant_tail_walk hcore hnd hdis hW_eq hedg (pref := pre) (x := pL) (Or.inl rfl)
        have hVsubW : Vcore ⊆ W := hW_eq ▸ subset_union_left
        have hTsubW : insert (f ck.rootIdx) (pre ++ [pL]).toFinset ⊆ W :=
          insert_subset (hVsubW (isCore_mem hcore ck.rootIdx)) (hW_eq ▸ subset_union_right)
        have hinter_TV : ∀ z, z ∈ insert (f ck.rootIdx) (pre ++ [pL]).toFinset → z ∈ Vcore → z = f ck.rootIdx := by
          intro z hz1 hz2
          rcases mem_insert.mp hz1 with rfl | hzt
          · rfl
          · exact (hdis z (List.mem_toFinset.mp hzt) hz2).elim
        have hpt_in' : InSet (insert (f ck.rootIdx) (pre ++ [pL]).toFinset) ptail := by
          intro z hz; rw [hpt_sup] at hz
          rcases List.mem_cons.mp hz with rfl | hzt
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (List.mem_toFinset.mpr hzt)
        -- Helper: symmetric handler when (p_end, q_end, e_p, e_q) has p_end = pL!
        have handle_pL : ∀ (a b a' b' : Fin n),
            ((a = p ∧ b = q ∧ a' = p' ∧ b' = q') ∨ (a = q ∧ b = p ∧ a' = q' ∧ b' = p')) →
            a' = pL → FiveState G w U (defM G U) := by
          intro a b a' b' hsym ha'
          have hab : a ≠ b := by rcases hsym with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> [exact hpq; exact hpq.symm]
          have hab_adj : G.Adj a b := by rcases hsym with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> [exact hadj; exact hadj.symm]
          have hua : G.Adj u₂ a := by rcases hsym with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> [exact hup; exact huq]
          have hub : G.Adj u₂ b := by rcases hsym with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> [exact huq; exact hup]
          have hwua : w s(u₂, a) = 1 := by rcases hsym with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> [exact hwup; exact hwuq]
          have hwub : w s(u₂, b) = 1 := by rcases hsym with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> [exact hwuq; exact hwup]
          have haH : a ∈ H := by rcases hsym with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> simp [H]
          have hbH : b ∈ H := by rcases hsym with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> simp [H]
          have haa' : G.Adj a a' := by rcases hsym with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ <;> [exact hpp'; exact hqq']
          have hbb' : G.Adj b b' := by rcases hsym with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ <;> [exact hqq'; exact hpp']
          have ha'W : a' ∈ W := by rcases hsym with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> [exact hp'W; exact hq'W]
          have hb'W : b' ∈ W := by rcases hsym with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> [exact hq'W; exact hp'W]
          have ha'b' : a' ≠ b' := by rcases hsym with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> [exact hp'q'; exact Ne.symm hp'q']
          have hwpq_ab : w s(a, b) = w s(p, q) := by rcases hsym with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> [rfl; rw [Sym2.eq_swap]]
          -- First: b' MUST be in Vcore \ {f rootIdx} (else f rootIdx is a cut-vertex of U!)
          have hb'_in_V : b' ∈ Vcore ∧ b' ≠ f ck.rootIdx := by
            by_contra hnot
            -- S = Vcore.erase (f rootIdx) is separated from H ∪ tail in U.erase (f rootIdx)!
            have h1_lt : 1 < ck.size := by cases ck <;> decide
            let i1 : Fin ck.size := ⟨1, h1_lt⟩
            have hi1_ne : f i1 ≠ f ck.rootIdx := fun h => by
              have := congrArg Fin.val (hcore.2.1 h); simp [i1, CoreKind.rootIdx] at this
            have hfrU : f ck.rootIdx ∈ U := hWsub (hVsubW (isCore_mem hcore ck.rootIdx))
            have hcut := not_isConnSet_of_sep (G := G) (U := U.erase (f ck.rootIdx))
              (S := Vcore.erase (f ck.rootIdx)) (x := f i1) (y := u₂)
              (mem_erase.mpr ⟨hi1_ne, hWsub (hVsubW (isCore_mem hcore i1))⟩)
              (mem_erase.mpr ⟨hi1_ne, isCore_mem hcore i1⟩)
              (mem_erase.mpr ⟨fun h => (mem_sdiff.mp (hVsubW (isCore_mem hcore ck.rootIdx))).2 (by simp [H, h]), hu2⟩)
              (fun h => (mem_sdiff.mp (hVsubW (mem_of_mem_erase h))).2 (by simp [H]))
              (fun x hx y hy hynot had => by
                have hxV : x ∈ Vcore := mem_of_mem_erase hx
                have hxW : x ∈ W := hVsubW hxV
                have hxr : x ≠ f ck.rootIdx := ne_of_mem_erase hx
                have hyr : y ≠ f ck.rootIdx := ne_of_mem_erase hy
                have hyU : y ∈ U := mem_of_mem_erase hy
                by_cases hyW : y ∈ W
                · have hy_notV : y ∉ Vcore := fun hv => hynot (mem_erase.mpr ⟨hyr, hv⟩)
                  have hyl := (hedg x hxW y hyW (Or.inr hy_notV)).mp had
                  have hx_mem := (isAdjInList_mem hyl).1
                  rcases List.mem_cons.mp hx_mem with h1 | h2
                  · exact hxr h1
                  · exact hdis x h2 hxV
                · have hyH : y ∈ H := by by_contra h; exact hyW (mem_sdiff.mpr ⟨hyU, h⟩)
                  have hx_eq_b' : x = b' := by
                    simp only [H, mem_insert, mem_singleton] at hyH
                    have hxa' : x ≠ a' := fun h => hdis pL hpL_t (ha' ▸ h ▸ hxV)
                    rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
                    · rcases hyH with rfl | rfl | rfl
                      · exact (hno_u2W x hxW had.symm).elim
                      · exact (hxa' ((honly_pW x hxW).mp had.symm)).elim
                      · exact (honly_qW x hxW).mp had.symm
                    · rcases hyH with rfl | rfl | rfl
                      · exact (hno_u2W x hxW had.symm).elim
                      · exact (honly_pW x hxW).mp had.symm
                      · exact (hxa' ((honly_qW x hxW).mp had.symm)).elim
                  exact hnot ⟨hx_eq_b' ▸ hxV, hx_eq_b' ▸ hxr⟩)
            exact hcut (h2conn (f ck.rootIdx) hfrU)
          obtain ⟨jb', _, hjb'⟩ := mem_image.mp (hcore.2.2.1 ▸ hb'_in_V.1)
          have hjb'_ne0 : jb' ≠ ck.rootIdx := fun h => hb'_in_V.2 (hjb'.symm.trans (congrArg f h))
          rcases zmod3_cases (w s(p, q)) with hw0 | hw1 | hw2
          · -- w(p,q) = 0
            by_cases hd01 : ck = .diamond ∧ jb'.val = 1
            · -- Diamond with b' = f 1 and a' = pL -> compressed-tail EdgeRealizer + close_deg2_tri_diamond_w0!
              obtain ⟨rfl, hjb1⟩ := hd01
              have hjb_eq : jb' = 1 := Fin.ext hjb1
              subst hjb_eq
              let p04 : G.Walk (f 0) a := ptail.append (Walk.cons (ha' ▸ haa'.symm) .nil)
              have ha_not_pt : a ∉ ptail.support := fun h => (mem_sdiff.mp (hpt_in a h)).2 haH
              have hp04_path : p04.IsPath := isPath_append_of_inter hpt_path (by simp [(ha' ▸ haa'.symm).ne])
                (fun z hz1 hz2 => by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
                  exact hz2.elim id (fun h => (ha_not_pt (h ▸ hz1)).elim))
              have hp04_in : InSet U p04 := inSet_append (inSet_mono hWsub hpt_in)
                (inSet_cons (hWsub hpL_W) (inSet_nil (hHsub haH)))
              have hp04_int : ∀ z ∈ p04.support, z ≠ f 0 → z ≠ a → z ∈ (pre ++ [pL]).toFinset := by
                intro z hz hz0 hza
                rcases mem_support_append_iff'.mp hz with h1 | h2
                · change z ∈ ptail.support at h1; rw [hpt_sup] at h1
                  rcases List.mem_cons.mp h1 with rfl | h1'
                  · exact (hz0 rfl).elim
                  · exact List.mem_toFinset.mpr h1'
                · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
                  rcases h2 with rfl | rfl
                  · exact List.mem_toFinset.mpr hpL_t
                  · exact (hza rfl).elim
              have htInt_disj : ∀ z ∈ (pre ++ [pL]).toFinset, z ∉ Vcore ∧ z ≠ a ∧ z ≠ b ∧ z ≠ u₂ := by
                intro z hz
                have hzt := List.mem_toFinset.mp hz
                have hzW : z ∈ W := hW_eq ▸ mem_union_right _ hz
                exact ⟨hdis z hzt, fun h => (mem_sdiff.mp hzW).2 (h ▸ haH),
                  fun h => (mem_sdiff.mp hzW).2 (h ▸ hbH), fun h => (mem_sdiff.mp hzW).2 (by simp [H, h])⟩
              have hm_c : ∀ i : Fin 4, 1 ≤ defM G U (f i) := fun i => by
                have hd := hdegW (f i) (hVsubW (isCore_mem hcore i))
                have hc := corePendant_degU_core hcore hnd hdis hW_eq hedg i
                have hne_a' : f i ≠ a' := fun h => hdis pL hpL_t (ha' ▸ h ▸ isCore_mem hcore i)
                have hdeg_fi : degU G U (f i) = degU G W (f i) + if f i = b' then 1 else 0 := by
                  rcases hsym with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
                  · rw [if_neg hne_a', add_zero] at hd; exact hd
                  · rw [if_neg hne_a', add_zero] at hd; exact hd
                unfold defM; rw [hdeg_fi, hc]
                fin_cases i <;> simp [CoreKind.deg, degDiamond, CoreKind.rootIdx, ← hjb', hcore.2.1.eq_iff]
              have hma1 : 1 ≤ defM G U a := by rcases hsym with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> omega
              have hmb1 : 1 ≤ defM G U b := by rcases hsym with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> omega
              have hau2 : a ≠ u₂ := by rcases hsym with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> assumption
              have hbu2 : b ≠ u₂ := by rcases hsym with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> assumption
              exact Or.inl (close_deg2_tri_diamond_w0 hno hcore (hVsubW.trans hWsub)
                (hHsub haH) (hHsub hbH) hu2
                (fun h => (mem_sdiff.mp (hVsubW h)).2 haH)
                (fun h => (mem_sdiff.mp (hVsubW h)).2 hbH)
                (fun h => (mem_sdiff.mp (hVsubW h)).2 (by simp [H]))
                hab hau2 hbu2 htInt_disj p04 hp04_path hp04_in hp04_int
                (hjb' ▸ hbb'.symm) hab_adj (hwpq_ab.trans hw0) hua hub hwua hwub
                (hm_c 0) (hm_c 1) (hm_c 2) (hm_c 3) hma1 hmb1 (by omega))
            · -- TwoPath Vcore (f 0) (f jb') + ptail.reverse -> TwoPath W a' b' -> zero cycle!
              have hnd01 : ¬ (ck = .diamond ∧ ((ck.rootIdx.val = 0 ∧ jb'.val = 1) ∨ (ck.rootIdx.val = 1 ∧ jb'.val = 0))) := by
                rintro ⟨h1, h2 | h2⟩
                · exact hd01 ⟨h1, h2.2⟩
                · have := h2.1; simp [CoreKind.rootIdx] at this
              have htp_W_ab : TwoPath G w W a' b' := by
                rw [ha', ← hjb']
                exact twoPath_append_path hTsubW hVsubW hinter_TV ptail.reverse hpt_path.reverse
                  (inSet_reverse hpt_in') (core_pair_twoPath hcore hjb'_ne0.symm hnd01)
              have htpH_ab : TwoPath G w H a b := by
                rcases hsym with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
                · exact htpH_pq_w0 hw0
                · exact twoPath_symm (htpH_pq_w0 hw0)
              exact (disjoint_twoPath_zeroCycle hno hdisHW haH hbH ha'W hb'W hab ha'b'
                haa' hbb' htpH_ab htp_W_ab).elim
          · exact (hwpq_ne1 hw1).elim
          · -- w(p,q) = 2: pick k ∈ Vcore \ {rootIdx, jb'} with m_W >= 1 and TwoPath (rootIdx, k) -> glue_disjoint_edge_C3!
            have hex_k : ∃ k : Fin ck.size, k ≠ ck.rootIdx ∧ k ≠ jb' ∧
                ¬ (ck = .diamond ∧ ((ck.rootIdx.val = 0 ∧ k.val = 1) ∨ (ck.rootIdx.val = 1 ∧ k.val = 0))) := by
              cases ck <;> fin_cases jb' <;> decide
            obtain ⟨k, hk0, hkb, hknd⟩ := hex_k
            have htp_W_ak : TwoPath G w W a' (f k) := by
              rw [ha']
              exact twoPath_append_path hTsubW hVsubW hinter_TV ptail.reverse hpt_path.reverse
                (inSet_reverse hpt_in') (core_pair_twoPath hcore hk0.symm hknd)
            have hmk : 1 ≤ defM G U (f k) := by
              have hd := hdegW (f k) (hVsubW (isCore_mem hcore k))
              have hc := corePendant_degU_core hcore hnd hdis hW_eq hedg k
              rw [if_neg (by simp [hk0]), add_zero] at hc
              have hne_a' : f k ≠ a' := fun h => hdis pL hpL_t (ha' ▸ h ▸ isCore_mem hcore k)
              have hne_b' : f k ≠ b' := fun h => hkb (hcore.2.1 (h.trans hjb'.symm))
              have hdeg_eq : degU G U (f k) = degU G W (f k) := by
                rcases hsym with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
                · rw [if_neg hne_a', if_neg hne_b'] at hd; omega
                · rw [if_neg hne_b', if_neg hne_a'] at hd; omega
              have hle3 : ck.deg k.val ≤ 3 := by cases ck <;> fin_cases k <;> decide
              unfold defM; omega
            have htpH_u2a : TwoPath G w H u₂ a := by
              rcases hsym with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
              · exact htpH_u2p_w2 hw2
              · exact htpH_u2q_w2 hw2
            exact Or.inl (Or.inr (Or.inr (Or.inr (glue_disjoint_edge_C3 hHsub hWsub hdisHW
              (by simp [H]) haH ha'W (hVsubW (isCore_mem hcore k)) (by omega) hmk haa' htpH_u2a htp_W_ak))))
        rcases hpL_pq with h1 | h2
        · exact handle_pL p q p' q' (Or.inl ⟨rfl, rfl, rfl, rfl⟩) h1.symm
        · exact handle_pL q p q' p' (Or.inr ⟨rfl, rfl, rfl, rfl⟩) h2.symm

lemma deg2_triangle_discharge {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {u₂ p q : Fin n}
    (hno : NoZeroCycle G w) (h2conn : IsTwoConn G U) (hmin2 : ∀ u ∈ U, 2 ≤ degU G U u)
    (hcard4 : 4 ≤ U.card)
    (hu2 : u₂ ∈ U) (hp : p ∈ U.erase u₂) (hq : q ∈ U.erase u₂)
    (hpq : p ≠ q) (hadj : G.Adj p q)
    (hup : G.Adj u₂ p) (huq : G.Adj u₂ q)
    (honly : ∀ z ∈ U.erase u₂, G.Adj u₂ z ↔ z = p ∨ z = q)
    (ih : ∀ U' : Finset (Fin n), U'.card < U.card → IsConnSet G U' → FiveState G w U' (defM G U')) :
    FiveState G w U (defM G U) := by
  let C := U.erase u₂
  have hdu2 : degU G U u₂ = 2 := by
    have heq : U.filter (G.Adj u₂) = {p, q} := by
      ext z; simp only [mem_filter, mem_insert, mem_singleton]
      exact ⟨fun ⟨hz, h⟩ => (honly z (mem_erase.mpr ⟨h.ne.symm, hz⟩)).mp h,
        fun h => h.elim (fun h1 => h1 ▸ ⟨mem_of_mem_erase hp, hup⟩) (fun h1 => h1 ▸ ⟨mem_of_mem_erase hq, huq⟩)⟩
    unfold degU; rw [heq, card_pair hpq]
  have hmax : ∀ u ∈ U, defM G U u ≤ defM G U u₂ := fun u hu => by
    have h2 := hmin2 u hu; unfold defM; rw [hdu2]; omega
  rcases ih C (card_erase_lt_of_mem hu2) (h2conn u₂ hu2) with
      (hAc | hBc | hC2c | hC3c) | ⟨c, ck, Vcore, f, tail, hcore, hnd, hdis, hCV, hedg⟩
  · -- ConfigA on C: impossible since degU G U x >= 2
    exfalso
    obtain ⟨x, hx, h4⟩ := hAc
    have hdx : degU G U x = degU G C x + if G.Adj u₂ x then 1 else 0 := degU_erase_eq (G := G) hu2 hx
    have h2 := hmin2 x (mem_of_mem_erase hx)
    unfold defM at h4; split_ifs at hdx <;> omega
  · -- ConfigB on C -> {x, y} = {p, q} with deg_C(p) = deg_C(q) = 1 -> C = {p, q} -> card U = 3 < 4!
    exfalso
    obtain ⟨x, hx, y, hy, hxy, h3x, h3y⟩ := hBc
    have hmem_pq : ∀ z ∈ C, 3 ≤ defM G C z → (z = p ∨ z = q) ∧ degU G C z = 1 := by
      intro z hz h3
      have hdz : degU G U z = degU G C z + if G.Adj u₂ z then 1 else 0 := degU_erase_eq (G := G) hu2 hz
      have h2 := hmin2 z (mem_of_mem_erase hz)
      unfold defM at h3
      have had_u2 : G.Adj u₂ z := by by_contra h; rw [if_neg h, add_zero] at hdz; omega
      exact ⟨(honly z hz).mp had_u2, by rw [if_pos had_u2] at hdz; omega⟩
    obtain ⟨hxpq, hdx1⟩ := hmem_pq x hx h3x
    obtain ⟨hypq, hdy1⟩ := hmem_pq y hy h3y
    have hdp1 : degU G C p = 1 := by
      rcases hxpq with rfl | rfl
      · exact hdx1
      · rcases hypq with rfl | rfl
        · exact hdy1
        · exact (hxy rfl).elim
    have hdq1 : degU G C q = 1 := by
      rcases hxpq with rfl | rfl
      · rcases hypq with rfl | rfl
        · exact (hxy rfl).elim
        · exact hdy1
      · exact hdx1
    have hC_eq : C = {p, q} := by
      by_contra hne
      have hssub : ({p, q} : Finset (Fin n)) ⊂ C :=
        Finset.ssubset_iff_subset_ne.mpr ⟨insert_subset hp (singleton_subset_iff.mpr hq), fun h => hne h.symm⟩
      obtain ⟨z, hzC, hznot⟩ := Finset.exists_of_ssubset hssub
      have hpf : C.filter (G.Adj p) = {q} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdp1
        have hq_mem : q ∈ C.filter (G.Adj p) := mem_filter.mpr ⟨hq, hadj⟩
        rw [ha, mem_singleton] at hq_mem; rw [ha, hq_mem]
      have hqf : C.filter (G.Adj q) = {p} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdq1
        have hp_mem : p ∈ C.filter (G.Adj q) := mem_filter.mpr ⟨hp, hadj.symm⟩
        rw [ha, mem_singleton] at hp_mem; rw [ha, hp_mem]
      have hcut := not_isConnSet_of_sep (G := G) (U := C) (S := {p, q}) (x := p) (y := z)
        hp (by simp) hzC hznot (fun a ha b hb hbnot had => by
          simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl
          · have hb_eq := mem_singleton.mp (hpf ▸ mem_filter.mpr ⟨hb, had⟩)
            exact hbnot (by simp [hb_eq])
          · have hb_eq := mem_singleton.mp (hqf ▸ mem_filter.mpr ⟨hb, had⟩)
            exact hbnot (by simp [hb_eq]))
      exact hcut (h2conn u₂ hu2)
    have hcardC : (U.erase u₂).card = 2 := by change C.card = 2; rw [hC_eq, card_pair hpq]
    have := card_erase_of_mem hu2
    omega
  · -- ConfigC2 on C -> lift_configC2_max -> Close4 or StalledC2!
    rcases lift_configC2_max hno hu2 hmax hC2c with h4 | hst
    · exact Or.inl h4
    · obtain ⟨x, hx, y, hy, hxy, hux, huy, hmx1, hmy1, c, hc0, hwux, hwuy, _, _⟩ := hst
      have hx_pq := (honly x hx).mp hux
      have hy_pq := (honly y hy).mp huy
      have hdp3 : degU G U p = 3 := by
        rcases hx_pq with rfl | rfl
        · unfold defM at hmx1; have := hmin2 x (mem_of_mem_erase hx); omega
        · rcases hy_pq with rfl | rfl
          · unfold defM at hmy1; have := hmin2 y (mem_of_mem_erase hy); omega
          · exact (hxy rfl).elim
      have hdq3 : degU G U q = 3 := by
        rcases hx_pq with rfl | rfl
        · rcases hy_pq with rfl | rfl
          · exact (hxy rfl).elim
          · unfold defM at hmy1; have := hmin2 y (mem_of_mem_erase hy); omega
        · unfold defM at hmx1; have := hmin2 x (mem_of_mem_erase hx); omega
      have hwup : w s(u₂, p) = c := by
        rcases hx_pq with rfl | rfl
        · exact hwux
        · rcases hy_pq with rfl | rfl
          · exact hwuy
          · exact (hxy rfl).elim
      have hwuq : w s(u₂, q) = c := by
        rcases hx_pq with rfl | rfl
        · rcases hy_pq with rfl | rfl
          · exact (hxy rfl).elim
          · exact hwuy
        · exact hwux
      rcases zmod3_cases c with rfl | rfl | rfl
      · exact (hc0 rfl).elim
      · exact deg2_tri_stalled_one hno h2conn hmin2 hcard4 hu2 hp hq hpq hadj hup huq honly hdp3 hdq3 hwup hwuq ih
      · apply fiveState_neg
        exact deg2_tri_stalled_one (noZeroCycle_neg hno) h2conn hmin2 hcard4 hu2 hp hq hpq hadj hup huq honly hdp3 hdq3
          (by rw [hwup]; decide) (by rw [hwuq]; decide)
          (fun U' hlt hconn => by
            -- Negate IH result!
            have := ih U' hlt hconn
            have hneg := fiveState_neg (w := fun e => -w e) (by simpa [neg_neg] using this)
            exact hneg)
  · exact Or.inl (Or.inr (Or.inr (Or.inr (lift_configC3_max hno hu2 hmax hC3c))))
  · cases tail with
    | nil =>
      have hCV' : C = Vcore := by simpa using hCV
      exact close_L0_sin hno hcore hu2 hCV' hmax ⟨p, hCV' ▸ hp, hup⟩
    | cons t1 rest =>
      -- tail != [] impossible by IsTwoConn G U!
      exfalso
      obtain ⟨pre, pL, htail⟩ := list_split_last (t1 :: rest) (List.cons_ne_nil _ _)
      rw [htail] at hnd hdis hCV hedg
      have hpL_t : pL ∈ pre ++ [pL] := by simp
      have hpL_C : pL ∈ C := hCV ▸ mem_union_right _ (List.mem_toFinset.mpr hpL_t)
      have hd_pL_C : degU G C pL = 1 := corePendant_degU_last hcore hnd hdis hCV hedg
      have hd_pL_U := degU_erase_eq (G := G) hu2 hpL_C
      have hupL : G.Adj u₂ pL := by
        have h2 := hmin2 pL (mem_of_mem_erase hpL_C)
        by_contra h; rw [if_neg h, add_zero, hd_pL_C] at hd_pL_U; omega
      have hq_other : ∃ q₀ ∈ C, q₀ ≠ pL ∧ G.Adj u₂ q₀ ∧ G.Adj pL q₀ ∧
          (∀ z ∈ C, G.Adj u₂ z ↔ z = pL ∨ z = q₀) := by
        rcases (honly pL hpL_C).mp hupL with rfl | rfl
        · exact ⟨q, hq, hpq.symm, huq, hadj, honly⟩
        · exact ⟨p, hp, hpq, hup, hadj.symm, fun z hz => by rw [honly z hz]; tauto⟩
      obtain ⟨q₀, hq0C, hq0ne, huq0, hpLq0, honly'⟩ := hq_other
      have hpL_only : ∀ z ∈ C, G.Adj pL z ↔ z = q₀ := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hd_pL_C
        have hmem : q₀ ∈ C.filter (G.Adj pL) := mem_filter.mpr ⟨hq0C, hpLq0⟩
        rw [ha, mem_singleton] at hmem
        intro z hz
        constructor
        · intro h; exact (mem_singleton.mp (ha ▸ mem_filter.mpr ⟨hz, h⟩)).trans hmem.symm
        · rintro rfl; exact hpLq0
      -- Pick z ∈ Vcore.erase q₀ (exists since Vcore.card >= 4!)
      have hVcard : 4 ≤ Vcore.card := by rw [isCore_card hcore]; cases ck <;> decide
      have hne_Vz : (Vcore.erase q₀).Nonempty := by
        rw [← card_pos]
        by_cases h : q₀ ∈ Vcore
        · rw [card_erase_of_mem h]; omega
        · rw [erase_eq_of_notMem h]; omega
      obtain ⟨z, hz⟩ := hne_Vz
      have hzV : z ∈ Vcore := mem_of_mem_erase hz
      have hzq0 : z ≠ q₀ := ne_of_mem_erase hz
      have hzC : z ∈ C := hCV ▸ mem_union_left _ hzV
      have hzu2 : z ≠ u₂ := ne_of_mem_erase hzC
      have hzpL : z ≠ pL := fun h => hdis pL hpL_t (h ▸ hzV)
      have hcut := not_isConnSet_of_sep (G := G) (U := U.erase q₀) (S := {u₂, pL}) (x := u₂) (y := z)
        (mem_erase.mpr ⟨huq0.ne, hu2⟩) (by simp)
        (mem_erase.mpr ⟨hzq0, mem_of_mem_erase hzC⟩) (by simp [hzu2, hzpL])
        (fun a ha b hb hbnot had => by
          have hbq0 : b ≠ q₀ := ne_of_mem_erase hb
          have hbU : b ∈ U := mem_of_mem_erase hb
          have hbu2 : b ≠ u₂ := fun h => hbnot (by simp [h])
          have hbpL : b ≠ pL := fun h => hbnot (by simp [h])
          have hbC : b ∈ C := mem_erase.mpr ⟨hbu2, hbU⟩
          simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl
          · rcases (honly' b hbC).mp had with rfl | rfl
            · exact hbpL rfl
            · exact hbq0 rfl
          · exact hbq0 ((hpL_only b hbC).mp had))
      exact hcut (h2conn q₀ (mem_of_mem_erase hq0C))

end Deg2Triangle

/-! ### Section 6g: Step 3b (StalledC2 deg-3) Discharges, Main 5-State Induction, and OMA.solution -/

section Step3bAndMain

variable {n : ℕ}

-- Core close for Step 3b-i (and Step 3b-ii deg(z) != 4): C = Vcore on G' = addVirtEdgeOn G C a b,
-- v has exact 3 neighbors a, b, d in C with ¬ G.Adj a b.
private lemma close_step3bi_one {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {ck : CoreKind} {U : Finset (Fin n)} {f : Fin ck.size → Fin n}
    {v a b d : Fin n} (hab : a ≠ b)
    (hno : NoZeroCycle G w)
    (hv : v ∈ U) (ha : a ∈ U.erase v) (hb : b ∈ U.erase v) (hd : d ∈ U.erase v)
    (had : a ≠ d) (hbd : b ≠ d) (hnadj : ¬ G.Adj a b)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvd : G.Adj v d)
    (honly : ∀ u ∈ U.erase v, G.Adj v u ↔ u = a ∨ u = b ∨ u = d)
    (hcore : IsCore (addVirtEdgeOn G (U.erase v) a b hab)
      (addVirtWeight w a b (w s(v, a) + w s(v, b))) 1 ck (U.erase v) f) :
    Close4 G w U (defM G U) := by
  let C := U.erase v
  let G' := addVirtEdgeOn G C a b hab
  let ewZ := w s(v, a) + w s(v, b)
  let w' := addVirtWeight w a b ewZ
  have hCsub : C ⊆ U := erase_subset v U
  have hv_not : v ∉ C := notMem_erase v U
  have hdv : degU G U v = 3 := by
    have heq : U.filter (G.Adj v) = {a, b, d} := by
      ext z; simp only [mem_filter, mem_insert, mem_singleton]
      exact ⟨fun ⟨hz, h⟩ => (honly z (mem_erase.mpr ⟨h.ne.symm, hz⟩)).mp h,
        fun h => by
          rcases h with rfl | rfl | rfl
          · exact ⟨hCsub ha, hva⟩
          · exact ⟨hCsub hb, hvb⟩
          · exact ⟨hCsub hd, hvd⟩⟩
    unfold degU; rw [heq, card_insert_of_notMem (by simp [hab, had]), card_pair hbd]
  have hmv1 : defM G U v = 1 := by unfold defM; rw [hdv]
  -- Locate indices of a, b, d in f
  have ha_img : a ∈ Finset.univ.image f := hcore.2.2.1 ▸ ha
  have hb_img : b ∈ Finset.univ.image f := hcore.2.2.1 ▸ hb
  have hd_img : d ∈ Finset.univ.image f := hcore.2.2.1 ▸ hd
  obtain ⟨ia, -, hfa⟩ := mem_image.mp ha_img
  obtain ⟨ib, -, hfb⟩ := mem_image.mp hb_img
  obtain ⟨ix, -, hfx⟩ := mem_image.mp hd_img
  have hab_adj' : G'.Adj (f ia) (f ib) := by
    rw [hfa, hfb]; exact ⟨⟨ha, hb⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hne_ab : ck.adj ia.val ib.val ≠ 0 := (hcore.2.2.2 ia ib).1.mp hab_adj'
  -- Order (iy, iz) so (iy.val, iz.val, ew) ∈ edgesOf ck
  have hex_ord : ∃ (iy iz : Fin ck.size),
      ((f iy = a ∧ f iz = b) ∨ (f iy = b ∧ f iz = a)) ∧
      (iy.val, iz.val, ck.adj iy.val iz.val - 1) ∈ edgesOf ck := by
    rcases core_edge_in_list ck ia ib hne_ab with h1 | h2
    · exact ⟨ia, ib, Or.inl ⟨hfa, hfb⟩, h1⟩
    · exact ⟨ib, ia, Or.inr ⟨hfb, hfa⟩, by rw [core_adj_symm]; exact h2⟩
  obtain ⟨iy, iz, hpair, hmem_edg⟩ := hex_ord
  have hne_yz : ck.adj iy.val iz.val ≠ 0 := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hcore.2.1 (h1.trans hfa.symm), hcore.2.1 (h2.trans hfb.symm)]; exact hne_ab
    · rw [hcore.2.1 (h1.trans hfb.symm), hcore.2.1 (h2.trans hfa.symm), core_adj_symm]; exact hne_ab
  have hix_ne_y : ix ≠ iy := fun h => by
    have h1 : d = f iy := hfx.symm.trans (congrArg f h)
    rcases hpair with ⟨hy, _⟩ | ⟨hy, _⟩
    · exact had (hy.symm.trans h1.symm)
    · exact hbd (hy.symm.trans h1.symm)
  have hix_ne_z : ix ≠ iz := fun h => by
    have h1 : d = f iz := hfx.symm.trans (congrArg f h)
    rcases hpair with ⟨_, hz⟩ | ⟨_, hz⟩
    · exact hbd (hz.symm.trans h1.symm)
    · exact had (hz.symm.trans h1.symm)
  have hvy : G.Adj v (f iy) := by rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
  have hvz : G.Adj v (f iz) := by rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> assumption
  have hvx : G.Adj v (f ix) := by rw [hfx]; exact hvd
  have hsym_eq : s(f iy, f iz) = s(a, b) := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]
  have hew_eq : w s(v, f iy) + w s(v, f iz) = ((ck.adj iy.val iz.val - 1 : Nat) : ZMod 3) := by
    have hw' : w' s(f iy, f iz) = if ck.adj iy.val iz.val = 1 then 0 else 1 := (hcore.2.2.2 iy iz).2 hne_yz
    have h1 : w' s(f iy, f iz) = ewZ := by simp [w', addVirtWeight, hsym_eq]
    have h2 : w s(v, f iy) + w s(v, f iz) = ewZ := by
      rcases hpair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> simp [ewZ, h1', h2', add_comm]
    rw [h2, ← h1, hw']
    rcases core_adj_val_1_or_2 ck iy iz hne_yz with h | h <;> simp [h]
  let ew := ck.adj iy.val iz.val - 1
  let wy := (w s(v, f iy)).val
  let wz := (ew + 3 - wy) % 3
  let wx := (w s(v, f ix)).val
  have hwy_lt : wy < 3 := (w s(v, f iy)).val_lt
  have hwx_lt : wx < 3 := (w s(v, f ix)).val_lt
  have hew_lt : ew < 3 := by rcases core_adj_val_1_or_2 ck iy iz hne_yz with h | h <;> simp [ew, h]
  have hwz_eq : ((wz : Nat) : ZMod 3) = w s(v, f iz) := by
    have hsum : ((wy : Nat) : ZMod 3) + ((wz : Nat) : ZMod 3) = ((ew : Nat) : ZMod 3) := by
      rw [← Nat.cast_add, ← ZMod.natCast_mod, show (wy + (ew + 3 - wy) % 3) % 3 = ew % 3 by omega,
        Nat.mod_eq_of_lt hew_lt]
    have hwyz : ((wy : Nat) : ZMod 3) = w s(v, f iy) := ZMod.natCast_zmod_val _
    rw [hwyz] at hsum
    exact add_left_cancel (hsum.trans hew_eq.symm)
  -- Real G edge on core pairs other than {iy, iz}
  have hcore_real : ∀ (p q : Fin ck.size),
      ¬ ((p = iy ∧ q = iz) ∨ (p = iz ∧ q = iy)) →
      ck.adj p.val q.val ≠ 0 →
      G.Adj (f p) (f q) ∧ w s(f p, f q) = ((ck.adj p.val q.val - 1 : Nat) : ZMod 3) := by
    intro p q hnot hne_pq
    have hne_s : s(f p, f q) ≠ s(a, b) := by
      intro heq
      rw [← hsym_eq, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot (Or.inl ⟨hcore.2.1 h1, hcore.2.1 h2⟩)
      · exact hnot (Or.inr ⟨hcore.2.1 h1, hcore.2.1 h2⟩)
    have hadj' : G'.Adj (f p) (f q) := (hcore.2.2.2 p q).1.mpr hne_pq
    have hadjG : G.Adj (f p) (f q) := by
      rcases hadj'.2 with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hG
      · exact (hne_s (by simp [h1, h2])).elim
      · exact (hne_s (by simp [h1, h2, Sym2.eq_swap])).elim
    have hw' : w' s(f p, f q) = if ck.adj p.val q.val = 1 then 0 else 1 := (hcore.2.2.2 p q).2 hne_pq
    have hw_eq : w s(f p, f q) = w' s(f p, f q) := by simp [w', addVirtWeight, hne_s]
    rw [hw_eq, hw']
    rcases core_adj_val_1_or_2 ck p q hne_pq with h1 | h2
    · exact ⟨hadjG, by simp [h1]⟩
    · exact ⟨hadjG, by simp [h2]⟩
  -- Build EdgeRealizer for adjStep3bi!
  let addF : Fin (ck.size + 1) → Fin n := fun ⟨i, _⟩ => if h : i < ck.size then f ⟨i, h⟩ else v
  have haddF_inj : Function.Injective addF := by
    intro ⟨p, hp⟩ ⟨q, hq⟩ heq
    simp only [addF] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (congrArg (Fin.val (n := ck.size)) (hcore.2.1 heq))
    · exact (hv_not (heq ▸ isCore_mem hcore ⟨p, h1⟩)).elim
    · exact (hv_not (heq.symm ▸ isCore_mem hcore ⟨q, h2⟩)).elim
    · exact Fin.ext (show p = q by omega)
  have R3bi : EdgeRealizer G w U addF (adjStep3bi ck.size ck.adj iy.val iz.val ix.val wy wz wx) := by
    refine EdgeRealizer.ofDirect (by omega) haddF_inj
      (fun ⟨i, _⟩ => by
        dsimp only [addF]; split_ifs with h
        · exact hCsub (isCore_mem hcore ⟨i, h⟩)
        · exact hv)
      (fun ⟨p, hp⟩ ⟨q, hq⟩ hne => ?_)
    simp only [adjStep3bi, addF] at hne ⊢
    by_cases hps : p < ck.size
    · by_cases hqs : q < ck.size
      · rw [dif_pos hps, dif_pos hqs]
        have h1 : (Nat.blt p ck.size && Nat.blt q ck.size) = true := by simp [Nat.blt_eq, hps, hqs]
        rw [if_pos h1] at hne ⊢
        by_cases hyz : ((Nat.beq p iy.val && Nat.beq q iz.val) || (Nat.beq p iz.val && Nat.beq q iy.val)) = true
        · rw [if_pos hyz] at hne; exact (hne rfl).elim
        · rw [if_neg hyz] at hne ⊢
          have hnot : ¬ ((⟨p, hps⟩ = iy ∧ ⟨q, hqs⟩ = iz) ∨ (⟨p, hps⟩ = iz ∧ ⟨q, hqs⟩ = iy)) := by
            intro h; apply hyz
            simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true]
            rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact Or.inl ⟨congrArg Fin.val h1', congrArg Fin.val h2'⟩
            · exact Or.inr ⟨congrArg Fin.val h1', congrArg Fin.val h2'⟩
          exact hcore_real ⟨p, hps⟩ ⟨q, hqs⟩ hnot hne
      · have hqeq : q = ck.size := by omega
        rw [dif_pos hps, dif_neg hqs]
        have h1 : (Nat.blt p ck.size && Nat.blt q ck.size) = false := by
          rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, Nat.blt_eq] at h; omega
        rw [h1] at hne ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
        by_cases hpy : p = iy.val
        · have h2 : ((Nat.beq p ck.size && Nat.beq q iy.val) || (Nat.beq p iy.val && Nat.beq q ck.size)) = true := by
            simp [hpy, hqeq]
          rw [if_pos h2] at hne ⊢
          have hfeq : f ⟨p, hps⟩ = f iy := congrArg f (Fin.ext hpy)
          rw [hfeq, Sym2.eq_swap]
          exact ⟨hvy.symm, by simp [wy]⟩
        · have h2 : ((Nat.beq p ck.size && Nat.beq q iy.val) || (Nat.beq p iy.val && Nat.beq q ck.size)) = false := by
            rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h; omega
          rw [h2] at hne ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
          by_cases hpz : p = iz.val
          · have h3 : ((Nat.beq p ck.size && Nat.beq q iz.val) || (Nat.beq p iz.val && Nat.beq q ck.size)) = true := by
              simp [hpz, hqeq]
            rw [if_pos h3] at hne ⊢
            have hfeq : f ⟨p, hps⟩ = f iz := congrArg f (Fin.ext hpz)
            rw [hfeq, Sym2.eq_swap]
            exact ⟨hvz.symm, by simpa using hwz_eq.symm⟩
          · have h3 : ((Nat.beq p ck.size && Nat.beq q iz.val) || (Nat.beq p iz.val && Nat.beq q ck.size)) = false := by
              rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h; omega
            rw [h3] at hne ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
            by_cases hpx : p = ix.val
            · have h4 : ((Nat.beq p ck.size && Nat.beq q ix.val) || (Nat.beq p ix.val && Nat.beq q ck.size)) = true := by
                simp [hpx, hqeq]
              rw [if_pos h4] at hne ⊢
              have hfeq : f ⟨p, hps⟩ = f ix := congrArg f (Fin.ext hpx)
              rw [hfeq, Sym2.eq_swap]
              exact ⟨hvx.symm, by simp [wx]⟩
            · have h4 : ((Nat.beq p ck.size && Nat.beq q ix.val) || (Nat.beq p ix.val && Nat.beq q ck.size)) = false := by
                rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h; omega
              rw [h4] at hne; simp at hne
    · have hpeq : p = ck.size := by omega
      rw [dif_neg hps]
      by_cases hqs : q < ck.size
      · rw [dif_pos hqs]
        have h1 : (Nat.blt p ck.size && Nat.blt q ck.size) = false := by
          rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, Nat.blt_eq] at h; omega
        rw [h1] at hne ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
        by_cases hqy : q = iy.val
        · have h2 : ((Nat.beq p ck.size && Nat.beq q iy.val) || (Nat.beq p iy.val && Nat.beq q ck.size)) = true := by
            simp [hqy, hpeq]
          rw [if_pos h2] at hne ⊢
          have hfeq : f ⟨q, hqs⟩ = f iy := congrArg f (Fin.ext hqy)
          rw [hfeq]
          exact ⟨hvy, by simp [wy]⟩
        · have h2 : ((Nat.beq p ck.size && Nat.beq q iy.val) || (Nat.beq p iy.val && Nat.beq q ck.size)) = false := by
            rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h; omega
          rw [h2] at hne ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
          by_cases hqz : q = iz.val
          · have h3 : ((Nat.beq p ck.size && Nat.beq q iz.val) || (Nat.beq p iz.val && Nat.beq q ck.size)) = true := by
              simp [hqz, hpeq]
            rw [if_pos h3] at hne ⊢
            have hfeq : f ⟨q, hqs⟩ = f iz := congrArg f (Fin.ext hqz)
            rw [hfeq]
            exact ⟨hvz, by simpa using hwz_eq.symm⟩
          · have h3 : ((Nat.beq p ck.size && Nat.beq q iz.val) || (Nat.beq p iz.val && Nat.beq q ck.size)) = false := by
              rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h; omega
            rw [h3] at hne ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
            by_cases hqx : q = ix.val
            · have h4 : ((Nat.beq p ck.size && Nat.beq q ix.val) || (Nat.beq p ix.val && Nat.beq q ck.size)) = true := by
                simp [hqx, hpeq]
              rw [if_pos h4] at hne ⊢
              have hfeq : f ⟨q, hqs⟩ = f ix := congrArg f (Fin.ext hqx)
              rw [hfeq]
              exact ⟨hvx, by simp [wx]⟩
            · have h4 : ((Nat.beq p ck.size && Nat.beq q ix.val) || (Nat.beq p ix.val && Nat.beq q ck.size)) = false := by
                rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h; omega
              rw [h4] at hne; simp at hne
      · have hqeq : q = ck.size := by omega
        have h1 : (Nat.blt p ck.size && Nat.blt q ck.size) = false := by
          rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, Nat.blt_eq] at h; omega
        have h2 : ((Nat.beq p ck.size && Nat.beq q iy.val) || (Nat.beq p iy.val && Nat.beq q ck.size)) = false := by
          rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h; omega
        have h3 : ((Nat.beq p ck.size && Nat.beq q iz.val) || (Nat.beq p iz.val && Nat.beq q ck.size)) = false := by
          rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h; omega
        have h4 : ((Nat.beq p ck.size && Nat.beq q ix.val) || (Nat.beq p ix.val && Nat.beq q ck.size)) = false := by
          rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true] at h; omega
        rw [h1, h2, h3, h4] at hne; simp at hne
  -- Compute exact defM on addF i!
  have hdef_core : ∀ i : Fin ck.size,
      defM G U (f i) = 4 - ck.deg i.val - (if i = ix then 1 else 0) := by
    intro i
    have hiC : f i ∈ C := isCore_mem hcore i
    have hd_er : degU G U (f i) = degU G C (f i) + if G.Adj v (f i) then 1 else 0 := degU_erase_eq (G := G) hv hiC
    have hd_v : degU G' C (f i) = degU G C (f i) + if f i = a ∨ f i = b then 1 else 0 :=
      virt_degU (G := G) (C := C) (hab := hab) ha hb hnadj hiC
    have hd_core : degU G' C (f i) = ck.deg i.val := isCore_degU hcore i
    unfold defM
    by_cases hiy_i : f i = a ∨ f i = b
    · have hne_ix : i ≠ ix := fun h => by
        rw [h, hfx] at hiy_i
        rcases hiy_i with h1 | h1
        · exact had h1.symm
        · exact hbd h1.symm
      have hva_i : G.Adj v (f i) := by rcases hiy_i with h1 | h1 <;> rw [h1] <;> assumption
      rw [if_pos hiy_i] at hd_v
      rw [if_pos hva_i] at hd_er
      rw [if_neg hne_ix]; omega
    · rw [if_neg hiy_i, add_zero] at hd_v
      by_cases hix_i : i = ix
      · rw [if_pos hix_i]
        have hv_i : G.Adj v (f i) := by rw [hix_i, hfx]; exact hvd
        rw [if_pos hv_i] at hd_er; omega
      · rw [if_neg hix_i]
        have hnot_v : ¬ G.Adj v (f i) := by
          intro hadj
          rcases (honly (f i) hiC).mp hadj with h1 | h1 | h1
          · exact hiy_i (Or.inl h1)
          · exact hiy_i (Or.inr h1)
          · exact hix_i (hcore.2.1 (h1.trans hfx.symm))
        rw [if_neg hnot_v, add_zero] at hd_er; omega
  have hix_ne_vals : Nat.beq ix.val iy.val = false ∧ Nat.beq ix.val iz.val = false := by
    constructor
    · rw [Bool.eq_false_iff]; intro h; exact hix_ne_y (Fin.ext (nat_beq_true.mp h))
    · rw [Bool.eq_false_iff]; intro h; exact hix_ne_z (Fin.ext (nat_beq_true.mp h))
  -- Dispatch by CoreKind
  cases ck with
  | diamond =>
    have hchk0 := List.all_eq_true.mp grpChk3.2.2.2.1 (iy.val, iz.val, ew) hmem_edg
    have hchk1 := all4_true hchk0 ix.isLt
    simp only [hix_ne_vals.1, hix_ne_vals.2, Bool.false_or] at hchk1
    have hchk := all3_true (all3_true hchk1 hwy_lt) hwx_lt
    have hm_le : ∀ i : Fin 5,
        (if Nat.blt i.val 4 then 4 - degDiamond i.val - (if Nat.beq i.val ix.val then 1 else 0) else 1) ≤
          defM G U (addF i) := by
      intro ⟨i, hi⟩
      by_cases h4 : i < 4
      · simp only [addF, dif_pos h4, Nat.blt_eq, h4, ↓reduceIte]
        have hd := hdef_core ⟨i, h4⟩
        simp only [CoreKind.deg] at hd
        by_cases hix_i : (⟨i, h4⟩ : Fin 4) = ix
        · have hv' : Nat.beq i ix.val = true := by rw [nat_beq_true]; exact congrArg Fin.val hix_i
          rw [if_pos hix_i] at hd; rw [hv']; simp [hd]
        · have hv' : Nat.beq i ix.val = false := by
            rw [Bool.eq_false_iff]; intro h; exact hix_i (Fin.ext (nat_beq_true.mp h))
          rw [if_neg hix_i] at hd; rw [hv']; simp [hd]
      · simp only [addF, dif_neg h4, Nat.blt_eq, h4, ↓reduceIte, hmv1]
        exact le_refl _
    exact sound_pool_list hno R3bi hm_le (by decide) wf_step3bi_diamond hchk
  | k4 =>
    have hchk0 := List.all_eq_true.mp grpChk3.2.2.2.2.1 (iy.val, iz.val, ew) hmem_edg
    have hchk1 := all4_true hchk0 ix.isLt
    simp only [hix_ne_vals.1, hix_ne_vals.2, Bool.false_or] at hchk1
    have hchk := all3_true (all3_true hchk1 hwy_lt) hwx_lt
    have hm_le : ∀ i : Fin 5,
        (if Nat.blt i.val 4 then 1 - (if Nat.beq i.val ix.val then 1 else 0) else 1) ≤
          defM G U (addF i) := by
      intro ⟨i, hi⟩
      by_cases h4 : i < 4
      · simp only [addF, dif_pos h4, Nat.blt_eq, h4, ↓reduceIte]
        have hd := hdef_core ⟨i, h4⟩
        simp only [CoreKind.deg, degK4] at hd
        by_cases hix_i : (⟨i, h4⟩ : Fin 4) = ix
        · have hv' : Nat.beq i ix.val = true := by rw [nat_beq_true]; exact congrArg Fin.val hix_i
          rw [if_pos hix_i] at hd; rw [hv']; simp [hd]
        · have hv' : Nat.beq i ix.val = false := by
            rw [Bool.eq_false_iff]; intro h; exact hix_i (Fin.ext (nat_beq_true.mp h))
          rw [if_neg hix_i] at hd; rw [hv']; simp [hd]
      · simp only [addF, dif_neg h4, Nat.blt_eq, h4, ↓reduceIte, hmv1]
        exact le_refl _
    exact sound_pool_list hno R3bi hm_le (by decide) wf_step3bi_k4 hchk
  | k23p =>
    have hchk0 := List.all_eq_true.mp grpChk3.2.2.2.2.2.1 (iy.val, iz.val, ew) hmem_edg
    have hix_mem5 : ix.val ∈ ([0, 1, 2, 3, 4] : List Nat) := by fin_cases ix <;> decide
    have hchk1 := List.all_eq_true.mp hchk0 ix.val hix_mem5
    simp only [hix_ne_vals.1, hix_ne_vals.2, Bool.false_or] at hchk1
    have hchk := all3_true (all3_true hchk1 hwy_lt) hwx_lt
    have hm_le : ∀ i : Fin 6,
        (if Nat.blt i.val 5 then 4 - degK23p i.val - (if Nat.beq i.val ix.val then 1 else 0) else 1) ≤
          defM G U (addF i) := by
      intro ⟨i, hi⟩
      by_cases h5 : i < 5
      · simp only [addF, dif_pos h5, Nat.blt_eq, h5, ↓reduceIte]
        have hd := hdef_core ⟨i, h5⟩
        simp only [CoreKind.deg] at hd
        by_cases hix_i : (⟨i, h5⟩ : Fin 5) = ix
        · have hv' : Nat.beq i ix.val = true := by rw [nat_beq_true]; exact congrArg Fin.val hix_i
          rw [if_pos hix_i] at hd; rw [hv']; simp [hd]
        · have hv' : Nat.beq i ix.val = false := by
            rw [Bool.eq_false_iff]; intro h; exact hix_i (Fin.ext (nat_beq_true.mp h))
          rw [if_neg hix_i] at hd; rw [hv']; simp [hd]
      · simp only [addF, dif_neg h5, Nat.blt_eq, h5, ↓reduceIte, hmv1]
        exact le_refl _
    exact sound_pool_list hno R3bi hm_le (by decide) wf_step3bi_k23p hchk

-- Unified Step 3b-i / Step 3b-ii (deg_U d != 4) discharge!
private lemma step3bi_discharge {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {v a b d : Fin n}
    (hno : NoZeroCycle G w) (h2conn : IsTwoConn G U) (hmin3 : ∀ u ∈ U, 3 ≤ degU G U u)
    (hv : v ∈ U) (ha : a ∈ U.erase v) (hb : b ∈ U.erase v) (hd : d ∈ U.erase v)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hnadj : ¬ G.Adj a b)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvd : G.Adj v d)
    (honly : ∀ u ∈ U.erase v, G.Adj v u ↔ u = a ∨ u = b ∨ u = d)
    (hdeg_d : degU G U d ≠ 4)
    (ih_all : ∀ (G' : SimpleGraph (Fin n)) (w' : Sym2 (Fin n) → ZMod 3) (U' : Finset (Fin n)),
      U'.card < U.card → NoZeroCycle G' w' → IsConnSet G' U' → FiveState G' w' U' (defM G' U')) :
    FiveState G w U (defM G U) := by
  let C := U.erase v
  let G' := addVirtEdgeOn G C a b hab
  let ewZ := w s(v, a) + w s(v, b)
  let w' := addVirtWeight w a b ewZ
  have hCsub : C ⊆ U := erase_subset v U
  have hv_not : v ∉ C := notMem_erase v U
  have hU_ins : insert v C = U := insert_erase hv
  have hno' : NoZeroCycle G' w' := virt_noZeroCycle hno hv_not hnadj hva hvb rfl
  have hconn' : IsConnSet G' C := virt_isConnSet (h2conn v hv)
  have hClt : C.card < U.card := card_erase_lt_of_mem hv
  -- Degree & deficit relations between (G', C) and (G, U)
  have hdeg_rel : ∀ u ∈ C, degU G' C u = if u = d then degU G U u - 1 else degU G U u := by
    intro u hu
    have hd_er : degU G U u = degU G C u + if G.Adj v u then 1 else 0 := degU_erase_eq (G := G) hv hu
    have hd_v : degU G' C u = degU G C u + if u = a ∨ u = b then 1 else 0 :=
      virt_degU (G := G) (C := C) (hab := hab) ha hb hnadj hu
    by_cases hud : u = d
    · subst hud
      rw [if_pos rfl]; rw [if_pos hvd] at hd_er
      rw [if_neg (by push Not; exact ⟨had.symm, hbd.symm⟩), add_zero] at hd_v
      omega
    · rw [if_neg hud]
      by_cases huab : u = a ∨ u = b
      · have hvu : G.Adj v u := by rcases huab with rfl | rfl <;> assumption
        rw [if_pos huab] at hd_v; rw [if_pos hvu] at hd_er; omega
      · have hnotv : ¬ G.Adj v u := fun h => by
          rcases (honly u hu).mp h with rfl | rfl | rfl
          · exact huab (Or.inl rfl)
          · exact huab (Or.inr rfl)
          · exact hud rfl
        rw [if_neg huab, add_zero] at hd_v; rw [if_neg hnotv, add_zero] at hd_er; omega
  have hmin2' : ∀ u ∈ C, 2 ≤ degU G' C u := by
    intro u hu; have := hdeg_rel u hu; have := hmin3 u (hCsub hu); split_ifs at * <;> omega
  have hm_le2 : ∀ u ∈ C, defM G' C u ≤ 2 := by
    intro u hu; have := hmin2' u hu; unfold defM; omega
  have hm_eq2_d : ∀ u ∈ C, 2 ≤ defM G' C u → u = d := by
    intro u hu h2
    have hrel := hdeg_rel u hu
    have h3 := hmin3 u (hCsub hu)
    by_contra hne
    rw [if_neg hne] at hrel; unfold defM at h2; omega
  have hm_1_to_1 : ∀ u ∈ C, 1 ≤ defM G' C u → 1 ≤ defM G U u := by
    intro u hu h1
    have hrel := hdeg_rel u hu
    by_cases hud : u = d
    · subst hud; rw [if_pos rfl] at hrel; unfold defM at h1 ⊢; omega
    · rw [if_neg hud] at hrel; unfold defM at h1 ⊢; omega
  rcases ih_all G' w' C hClt hno' hconn' with
      (hA' | hB' | hC2' | hC3') | ⟨c, ck, Vcore, f, tail, hcore, hnd, hdis, hCV, hedg⟩
  · exfalso; obtain ⟨u, hu, h4⟩ := hA'; have := hm_le2 u hu; omega
  · exfalso; obtain ⟨u, hu, _, _, _, h3, _⟩ := hB'; have := hm_le2 u hu; omega
  · exfalso
    obtain ⟨u₁, hu1, u₂, hu2, hne, h21, h22, _⟩ := hC2'
    exact hne ((hm_eq2_d u₁ hu1 h21).trans (hm_eq2_d u₂ hu2 h22).symm)
  · obtain ⟨u₁, hu1, u₂, hu2, hne, h11, h12, htp'⟩ := hC3'
    left; right; right; right
    refine ⟨u₁, hCsub hu1, u₂, hCsub hu2, hne, hm_1_to_1 u₁ hu1 h11, hm_1_to_1 u₂ hu2 h12, ?_⟩
    rw [← hU_ins]
    exact virt_lift_threePath hv_not hnadj hva hvb rfl htp'
  · cases tail with
    | nil =>
      have hCV' : C = Vcore := by simpa using hCV
      rw [← hCV'] at hcore
      rcases isCore_to_one hcore with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact Or.inl (close_step3bi_one hab hno hv ha hb hd had hbd hnadj hva hvb hvd honly h1)
      · have hneg_w' : (fun e => -w' e) = addVirtWeight (fun e => -w e) a b (-w s(v, a) + -w s(v, b)) := by
          funext e; simp only [w', addVirtWeight, ewZ]; split_ifs <;> ring
        rw [hneg_w'] at h2
        exact Or.inl (close4_neg (close_step3bi_one hab (noZeroCycle_neg hno) hv ha hb hd had hbd hnadj hva hvb hvd honly h2))
    | cons t1 rest =>
      exfalso
      obtain ⟨pre, pL, htail⟩ := list_split_last (t1 :: rest) (List.cons_ne_nil _ _)
      rw [htail] at hnd hdis hCV hedg
      have hpL_C : pL ∈ C := hCV ▸ mem_union_right _ (List.mem_toFinset.mpr (by simp))
      have hd1 := corePendant_degU_last hcore hnd hdis hCV hedg
      have hd2 := hmin2' pL hpL_C
      omega

-- Close U = {x, y, z, v} K4 when G.Adj x y, G.Adj x z, G.Adj y z, w(v,x)=w(v,y)=1
private lemma close_stalled3_k4 {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {v x y z : Fin n}
    (hno : NoZeroCycle G w)
    (hU_eq : U = {x, y, z, v})
    (hxy : x ≠ y) (hxz : x ≠ z) (hxv : x ≠ v) (hyz : y ≠ z) (hyv : y ≠ v) (hzv : z ≠ v)
    (hax : G.Adj x y) (haxz : G.Adj x z) (hayz : G.Adj y z)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvz : G.Adj v z)
    (hwvx : w s(v, x) = 1) (hwvy : w s(v, y) = 1) :
    FiveState G w U (defM G U) := by
  have hxU : x ∈ U := by rw [hU_eq]; simp
  have hyU : y ∈ U := by rw [hU_eq]; simp
  have hzU : z ∈ U := by rw [hU_eq]; simp
  have hvU : v ∈ U := by rw [hU_eq]; simp
  have hU_card : U.card = 4 := by
    rw [hU_eq, card_insert_of_notMem (by simp [hxy, hxz, hxv]),
      card_insert_of_notMem (by simp [hyz, hyv]), card_pair hzv]
  have hdeg3 : ∀ u ∈ U, degU G U u = 3 := by
    intro u hu
    have hsub : U.filter (G.Adj u) = U.erase u := by
      ext t; simp only [mem_filter, mem_erase]
      constructor
      · exact fun ⟨ht, had⟩ => ⟨had.ne.symm, ht⟩
      · rintro ⟨hne, ht⟩
        refine ⟨ht, ?_⟩
        rw [hU_eq] at hu ht; simp only [mem_insert, mem_singleton] at hu ht
        rcases hu with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl
        all_goals first
          | exact (hne rfl).elim | exact hax | exact hax.symm | exact haxz | exact haxz.symm
          | exact hayz | exact hayz.symm | exact hvx | exact hvx.symm | exact hvy | exact hvy.symm
          | exact hvz | exact hvz.symm
    unfold degU; rw [hsub, card_erase_of_mem hu, hU_card]
  have hm1 : ∀ u ∈ U, defM G U u = 1 := fun u hu => by unfold defM; rw [hdeg3 u hu]
  let xy := (w s(x, y)).val
  let xz := (w s(x, z)).val
  let yz := (w s(y, z)).val
  let vz := (w s(v, z)).val
  by_cases hex : xy = 0 ∧ xz = 1 ∧ yz = 1 ∧ vz = 0
  · -- Exact K4 core! Mapping: 0 => x, 1 => v, 2 => y, 3 => z (weight-0 edges: (0,2)=(x,y), (1,3)=(v,z))
    obtain ⟨h0, h1, h2, h3⟩ := hex
    have hw_xy : w s(x, y) = 0 := by rw [← ZMod.natCast_zmod_val (w s(x, y))]; change ((xy : Nat) : ZMod 3) = 0; rw [h0]; rfl
    have hw_xz : w s(x, z) = 1 := by rw [← ZMod.natCast_zmod_val (w s(x, z))]; change ((xz : Nat) : ZMod 3) = 1; rw [h1]; rfl
    have hw_yz : w s(y, z) = 1 := by rw [← ZMod.natCast_zmod_val (w s(y, z))]; change ((yz : Nat) : ZMod 3) = 1; rw [h2]; rfl
    have hw_vz : w s(v, z) = 0 := by rw [← ZMod.natCast_zmod_val (w s(v, z))]; change ((vz : Nat) : ZMod 3) = 0; rw [h3]; rfl
    right
    let f : Fin 4 → Fin n := fun i => match i.val with | 0 => x | 1 => v | 2 => y | _ => z
    have hf_inj : Function.Injective f := by
      intro a b heq; fin_cases a <;> fin_cases b <;> simp only [f] at heq
      all_goals first
        | rfl | exact (hxy heq).elim | exact (hxy heq.symm).elim
        | exact (hxz heq).elim | exact (hxz heq.symm).elim | exact (hxv heq).elim | exact (hxv heq.symm).elim
        | exact (hyz heq).elim | exact (hyz heq.symm).elim | exact (hyv heq).elim | exact (hyv heq.symm).elim
        | exact (hzv heq).elim | exact (hzv heq.symm).elim
    have hU_img : U = Finset.univ.image f := by
      ext t; simp only [mem_image, mem_univ, true_and, hU_eq, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨1, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp only [f] <;> simp
    have hcore : IsCore G w 1 .k4 U f := by
      refine ⟨by decide, hf_inj, hU_img, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp only [f, CoreKind.adj]
      all_goals first
        | exact ⟨iff_of_false (G.loopless.irrefl _) (by decide), fun h => absurd h (by decide)⟩
        | exact ⟨iff_of_true hax (by decide), fun _ => by rw [hw_xy]; rfl⟩
        | exact ⟨iff_of_true hax.symm (by decide), fun _ => by rw [Sym2.eq_swap, hw_xy]; rfl⟩
        | exact ⟨iff_of_true haxz (by decide), fun _ => by rw [hw_xz]; rfl⟩
        | exact ⟨iff_of_true haxz.symm (by decide), fun _ => by rw [Sym2.eq_swap, hw_xz]; rfl⟩
        | exact ⟨iff_of_true hayz (by decide), fun _ => by rw [hw_yz]; rfl⟩
        | exact ⟨iff_of_true hayz.symm (by decide), fun _ => by rw [Sym2.eq_swap, hw_yz]; rfl⟩
        | exact ⟨iff_of_true hvx (by decide), fun _ => by rw [hwvx]; rfl⟩
        | exact ⟨iff_of_true hvx.symm (by decide), fun _ => by rw [Sym2.eq_swap, hwvx]; rfl⟩
        | exact ⟨iff_of_true hvy (by decide), fun _ => by rw [hwvy]; rfl⟩
        | exact ⟨iff_of_true hvy.symm (by decide), fun _ => by rw [Sym2.eq_swap, hwvy]; rfl⟩
        | exact ⟨iff_of_true hvz (by decide), fun _ => by rw [hw_vz]; rfl⟩
        | exact ⟨iff_of_true hvz.symm (by decide), fun _ => by rw [Sym2.eq_swap, hw_vz]; rfl⟩
    exact ⟨1, .k4, U, f, [], hcore, List.nodup_nil, fun _ h => (List.not_mem_nil h).elim,
      by simp, fun _ hx _ hy hnot => by rcases hnot with h | h <;> exact (h (by assumption)).elim⟩
  · -- Non-exception: close via chk_stalled3_with_vz!
    left
    let g : Fin 4 → Fin n := fun i => match i.val with | 0 => x | 1 => y | 2 => z | _ => v
    have hg_inj : Function.Injective g := by
      intro a b heq; fin_cases a <;> fin_cases b <;> simp only [g] at heq
      all_goals first
        | rfl | exact (hxy heq).elim | exact (hxy heq.symm).elim
        | exact (hxz heq).elim | exact (hxz heq.symm).elim | exact (hxv heq).elim | exact (hxv heq.symm).elim
        | exact (hyz heq).elim | exact (hyz heq.symm).elim | exact (hyv heq).elim | exact (hyv heq.symm).elim
        | exact (hzv heq).elim | exact (hzv heq.symm).elim
    have R : EdgeRealizer G w U g (adjStalled3 xy xz yz (vz + 1)) := by
      refine EdgeRealizer.ofDirect (by decide) hg_inj
        (fun i => by fin_cases i <;> simp only [g] <;> assumption) (fun a b hne => ?_)
      fin_cases a <;> fin_cases b <;> simp only [g, adjStalled3] at hne ⊢
      all_goals first
        | exact (hne rfl).elim
        | exact ⟨hax, by simp [xy]⟩ | exact ⟨hax.symm, by rw [Sym2.eq_swap]; simp [xy]⟩
        | exact ⟨haxz, by simp [xz]⟩ | exact ⟨haxz.symm, by rw [Sym2.eq_swap]; simp [xz]⟩
        | exact ⟨hayz, by simp [yz]⟩ | exact ⟨hayz.symm, by rw [Sym2.eq_swap]; simp [yz]⟩
        | exact ⟨hvx, by simp [hwvx]⟩ | exact ⟨hvx.symm, by rw [Sym2.eq_swap]; simp [hwvx]⟩
        | exact ⟨hvy, by simp [hwvy]⟩ | exact ⟨hvy.symm, by rw [Sym2.eq_swap]; simp [hwvy]⟩
        | exact ⟨hvz, by simp [vz]⟩ | exact ⟨hvz.symm, by rw [Sym2.eq_swap]; simp [vz]⟩
    have hchk0 := all3_true (all3_true (all3_true (all3_true grpChk0.2.2.2.2.2.2.1
      (w s(x, y)).val_lt) (w s(x, z)).val_lt) (w s(y, z)).val_lt) (w s(v, z)).val_lt
    have hex_f : (Nat.beq xy 0 && Nat.beq xz 1 && Nat.beq yz 1 && Nat.beq vz 0) = false := by
      rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, nat_beq_true] at h
      exact hex ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    rw [hex_f, Bool.false_or] at hchk0
    have hm_le : ∀ i : Fin 4, 1 ≤ defM G U (g i) := fun i => by
      have := hm1 (g i) (by fin_cases i <;> simp only [g] <;> assumption); omega
    exact sound_pool_list hno R hm_le (by decide) wf_stalled3_with_vz hchk0

-- Close 5-vertex case U = {v, x, y, z, a} in Step 3b-ii
private lemma close_step3bii_5vert {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {v x y z a : Fin n}
    (hno : NoZeroCycle G w)
    (hvU : v ∈ U) (hxU : x ∈ U) (hyU : y ∈ U) (hzU : z ∈ U) (haU : a ∈ U)
    (hvx_ne : v ≠ x) (hvy_ne : v ≠ y) (hvz_ne : v ≠ z) (hva_ne : v ≠ a)
    (hxy_ne : x ≠ y) (hxz_ne : x ≠ z) (hxa_ne : x ≠ a)
    (hyz_ne : y ≠ z) (hya_ne : y ≠ a) (hza_ne : z ≠ a)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvz : G.Adj v z)
    (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxa : G.Adj x a) (hya : G.Adj y a) (hza : G.Adj z a)
    (hwvx : w s(v, x) = 1) (hwvy : w s(v, y) = 1)
    (htrip : ((w s(v, z)).val, (w s(x, z)).val, (w s(y, z)).val) ∈ triples3bii)
    (hmv : 1 ≤ defM G U v) (hmx : 1 ≤ defM G U x) (hmy : 1 ≤ defM G U y) (hma : 1 ≤ defM G U a) :
    Close4 G w U (defM G U) := by
  let ez := (w s(v, z)).val
  let ex := (w s(x, z)).val
  let ey := (w s(y, z)).val
  let wx := (w s(x, a)).val
  let wy := (w s(y, a)).val
  let wz := (w s(z, a)).val
  let g : Fin 5 → Fin n := fun i => match i.val with | 0 => v | 1 => x | 2 => y | 3 => z | _ => a
  have hg_inj : Function.Injective g := by
    intro p q heq; fin_cases p <;> fin_cases q <;> simp only [g] at heq
    all_goals first
      | rfl
      | exact (hvx_ne heq).elim | exact (hvx_ne heq.symm).elim
      | exact (hvy_ne heq).elim | exact (hvy_ne heq.symm).elim
      | exact (hvz_ne heq).elim | exact (hvz_ne heq.symm).elim
      | exact (hva_ne heq).elim | exact (hva_ne heq.symm).elim
      | exact (hxy_ne heq).elim | exact (hxy_ne heq.symm).elim
      | exact (hxz_ne heq).elim | exact (hxz_ne heq.symm).elim
      | exact (hxa_ne heq).elim | exact (hxa_ne heq.symm).elim
      | exact (hyz_ne heq).elim | exact (hyz_ne heq.symm).elim
      | exact (hya_ne heq).elim | exact (hya_ne heq.symm).elim
      | exact (hza_ne heq).elim | exact (hza_ne heq.symm).elim
  have R : EdgeRealizer G w U g (adj5vert ez ex ey wx wy wz) := by
    refine EdgeRealizer.ofDirect (by decide) hg_inj
      (fun i => by fin_cases i <;> simp only [g] <;> assumption) (fun p q hne => ?_)
    fin_cases p <;> fin_cases q <;> simp only [g, adj5vert] at hne ⊢
    all_goals first
      | exact (hne rfl).elim
      | exact ⟨hvx, by simp [hwvx]⟩ | exact ⟨hvx.symm, by rw [Sym2.eq_swap]; simp [hwvx]⟩
      | exact ⟨hvy, by simp [hwvy]⟩ | exact ⟨hvy.symm, by rw [Sym2.eq_swap]; simp [hwvy]⟩
      | exact ⟨hvz, by simp [ez]⟩ | exact ⟨hvz.symm, by rw [Sym2.eq_swap]; simp [ez]⟩
      | exact ⟨hxz, by simp [ex]⟩ | exact ⟨hxz.symm, by rw [Sym2.eq_swap]; simp [ex]⟩
      | exact ⟨hyz, by simp [ey]⟩ | exact ⟨hyz.symm, by rw [Sym2.eq_swap]; simp [ey]⟩
      | exact ⟨hxa, by simp [wx]⟩ | exact ⟨hxa.symm, by rw [Sym2.eq_swap]; simp [wx]⟩
      | exact ⟨hya, by simp [wy]⟩ | exact ⟨hya.symm, by rw [Sym2.eq_swap]; simp [wy]⟩
      | exact ⟨hza, by simp [wz]⟩ | exact ⟨hza.symm, by rw [Sym2.eq_swap]; simp [wz]⟩
  have hchk0 := List.all_eq_true.mp grpChk3.2.2.2.2.2.2.1 (ez, ex, ey) htrip
  have hchk := all3_true (all3_true (all3_true hchk0 (w s(x, a)).val_lt) (w s(y, a)).val_lt) (w s(z, a)).val_lt
  have hm_le : ∀ i : Fin 5, (if Nat.beq i.val 3 then 0 else 1) ≤ defM G U (g i) := by
    intro i; fin_cases i <;> simp only [g]
    · exact hmv
    · exact hmx
    · exact hmy
    · exact Nat.zero_le _
    · exact hma
  exact sound_pool_list hno R hm_le (by decide) wf_step3bii_5vert hchk

private lemma zmod3_triples_8 (a b c : ZMod 3)
    (h1 : 1 + b + a ≠ 0) (h2 : 1 + c + a ≠ 0) (h3 : 2 + b + c ≠ 0) :
    ((a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 2 ∧ c = 1)) ∨
    ((a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨
     (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 1 ∧ c = 1)) := by
  rcases zmod3_cases a with rfl | rfl | rfl <;>
    rcases zmod3_cases b with rfl | rfl | rfl <;>
    rcases zmod3_cases c with rfl | rfl | rfl <;>
    first | (exfalso; apply h1; decide) | (exfalso; apply h2; decide) | (exfalso; apply h3; decide) | simp

-- Step 3b-ii discharge when ¬ G.Adj x y, G.Adj x z, G.Adj y z, deg_U v = deg_U x = deg_U y = 3,
-- deg_U z = 4, w(v, x) = w(v, y) = 1.
private lemma step3bii_discharge {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {v x y z : Fin n}
    (hno : NoZeroCycle G w) (h2conn : IsTwoConn G U) (hmin3 : ∀ u ∈ U, 3 ≤ degU G U u)
    (hv : v ∈ U) (hx : x ∈ U.erase v) (hy : y ∈ U.erase v) (hz : z ∈ U.erase v)
    (hxy : x ≠ y) (hxz_ne : x ≠ z) (hyz_ne : y ≠ z)
    (hnxy : ¬ G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvz : G.Adj v z)
    (honly_v : ∀ u ∈ U.erase v, G.Adj v u ↔ u = x ∨ u = y ∨ u = z)
    (hdx3 : degU G U x = 3) (hdy3 : degU G U y = 3) (hdz4 : degU G U z = 4)
    (hwvx : w s(v, x) = 1) (hwvy : w s(v, y) = 1)
    (ih : ∀ U' : Finset (Fin n), U'.card < U.card → IsConnSet G U' → FiveState G w U' (defM G U')) :
    FiveState G w U (defM G U) := by
  have hxU : x ∈ U := mem_of_mem_erase hx
  have hyU : y ∈ U := mem_of_mem_erase hy
  have hzU : z ∈ U := mem_of_mem_erase hz
  have hxv : x ≠ v := ne_of_mem_erase hx
  have hyv : y ≠ v := ne_of_mem_erase hy
  have hzv : z ≠ v := ne_of_mem_erase hz
  have hdv3 : degU G U v = 3 := by
    have heq : U.filter (G.Adj v) = {x, y, z} := by
      ext t; simp only [mem_filter, mem_insert, mem_singleton]
      exact ⟨fun ⟨ht, h⟩ => (honly_v t (mem_erase.mpr ⟨h.ne.symm, ht⟩)).mp h,
        fun h => by
          rcases h with rfl | rfl | rfl
          · exact ⟨hxU, hvx⟩
          · exact ⟨hyU, hvy⟩
          · exact ⟨hzU, hvz⟩⟩
    unfold degU; rw [heq, card_insert_of_notMem (by simp [hxy, hxz_ne]), card_pair hyz_ne]
  have hmv1 : defM G U v = 1 := by unfold defM; rw [hdv3]
  have hmx1 : defM G U x = 1 := by unfold defM; rw [hdx3]
  have hmy1 : defM G U y = 1 := by unfold defM; rw [hdy3]
  -- Eliminate forbidden weight triples via 3-cycles and 4-cycle inside H = {v, x, y, z}
  have htri_vx : 1 + w s(x, z) + w s(v, z) ≠ 0 := by
    intro h0
    have hcyc := isCycle_cons_append_edge (p := Walk.cons hxz .nil) hxz_ne hvx hvz.symm (by simp [hxz.ne]) (by simp [hxv.symm, hzv.symm])
    apply hno v _ hcyc
    rw [walkWeight_cons, walkWeight_append, walkWeight_cons, walkWeight_cons, walkWeight_nil, walkWeight_nil,
      add_zero, add_zero, Sym2.eq_swap (a := z) (b := v), hwvx]
    linear_combination h0
  have htri_vy : 1 + w s(y, z) + w s(v, z) ≠ 0 := by
    intro h0
    have hcyc := isCycle_cons_append_edge (p := Walk.cons hyz .nil) hyz_ne hvy hvz.symm (by simp [hyz.ne]) (by simp [hyv.symm, hzv.symm])
    apply hno v _ hcyc
    rw [walkWeight_cons, walkWeight_append, walkWeight_cons, walkWeight_cons, walkWeight_nil, walkWeight_nil,
      add_zero, add_zero, Sym2.eq_swap (a := z) (b := v), hwvy]
    linear_combination h0
  have hcyc4 : 2 + w s(x, z) + w s(y, z) ≠ 0 := by
    intro h0
    let p_xy : G.Walk x y := Walk.cons hxz (Walk.cons hyz.symm .nil)
    have hp_xy : p_xy.IsPath := by rw [Walk.isPath_def]; simp [p_xy, hxz_ne, hxy, hyz_ne.symm]
    have hcyc := isCycle_cons_append_edge hxy hvx hvy.symm hp_xy (by simp [p_xy, hxv.symm, hzv.symm, hyv.symm])
    apply hno v _ hcyc
    rw [walkWeight_cons, walkWeight_append, walkWeight_cons, walkWeight_cons, walkWeight_cons,
      walkWeight_nil, walkWeight_nil, add_zero, add_zero,
      Sym2.eq_swap (a := y) (b := v), Sym2.eq_swap (a := z) (b := y), hwvx, hwvy]
    linear_combination h0
  let H : Finset (Fin n) := {v, x, y, z}
  have hHsub : H ⊆ U := by
    intro t ht; simp only [H, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  -- Helper: ThreePath inside H from x to y closes immediately to ConfigC3!
  have mkC3_xy : (w s(v, z) = 0 ∧ w s(x, z) = 0 ∧ w s(y, z) = 0) ∨
      (w s(v, z) = 2 ∧ w s(x, z) = 1 ∧ w s(y, z) = 2) ∨
      (w s(v, z) = 2 ∧ w s(x, z) = 2 ∧ w s(y, z) = 1) → FiveState G w U (defM G U) := by
    intro hcases
    left; right; right; right
    refine ⟨x, hxU, y, hyU, hxy, by omega, by omega, ?_⟩
    let p_xvy : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvy .nil)
    let p_xzy : G.Walk x y := Walk.cons hxz (Walk.cons hyz.symm .nil)
    let p_xvzy : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvz (Walk.cons hyz.symm .nil))
    let p_xzvy : G.Walk x y := Walk.cons hxz (Walk.cons hvz.symm (Walk.cons hvy .nil))
    have hp1 : p_xvy.IsPath := by rw [Walk.isPath_def]; simp [p_xvy, hxv, hxy, hyv.symm]
    have hp2 : p_xzy.IsPath := by rw [Walk.isPath_def]; simp [p_xzy, hxz_ne, hxy, hyz_ne.symm]
    have hp3 : p_xvzy.IsPath := by rw [Walk.isPath_def]; simp [p_xvzy, hxv, hxz_ne, hxy, hzv.symm, hyv.symm, hyz_ne.symm]
    have hp4 : p_xzvy.IsPath := by rw [Walk.isPath_def]; simp [p_xzvy, hxz_ne, hxv, hxy, hzv, hyz_ne.symm, hyv.symm]
    have hi1 : InSet U p_xvy := inSet_cons hxU (inSet_cons hv (inSet_nil hyU))
    have hi2 : InSet U p_xzy := inSet_cons hxU (inSet_cons hzU (inSet_nil hyU))
    have hi3 : InSet U p_xvzy := inSet_cons hxU (inSet_cons hv (inSet_cons hzU (inSet_nil hyU)))
    have hi4 : InSet U p_xzvy := inSet_cons hxU (inSet_cons hzU (inSet_cons hv (inSet_nil hyU)))
    intro t
    rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rcases zmod3_cases t with rfl | rfl | rfl
      · exact ⟨p_xzy, hp2, hi2, by simp only [p_xzy, walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := z) (b := y), h2, h3]⟩
      · exact ⟨p_xvzy, hp3, hi3, by simp only [p_xvzy, walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := x) (b := v), Sym2.eq_swap (a := z) (b := y), hwvx, h1, h3]⟩
      · exact ⟨p_xvy, hp1, hi1, by simp only [p_xvy, walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := x) (b := v), hwvx, hwvy]; decide⟩
    · rcases zmod3_cases t with rfl | rfl | rfl
      · exact ⟨p_xzy, hp2, hi2, by simp only [p_xzy, walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := z) (b := y), h2, h3]; decide⟩
      · exact ⟨p_xzvy, hp4, hi4, by simp only [p_xzvy, walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := z) (b := v), hwvy, h1, h2]; decide⟩
      · exact ⟨p_xvy, hp1, hi1, by simp only [p_xvy, walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := x) (b := v), hwvx, hwvy]; decide⟩
    · rcases zmod3_cases t with rfl | rfl | rfl
      · exact ⟨p_xzy, hp2, hi2, by simp only [p_xzy, walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := z) (b := y), h2, h3]; decide⟩
      · exact ⟨p_xvzy, hp3, hi3, by simp only [p_xvzy, walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := x) (b := v), Sym2.eq_swap (a := z) (b := y), hwvx, h1, h3]; decide⟩
      · exact ⟨p_xvy, hp1, hi1, by simp only [p_xvy, walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := x) (b := v), hwvx, hwvy]; decide⟩
  -- Check if we are in one of the 3 immediate ConfigC3 triples or the 5 remaining triples!
  rcases zmod3_triples_8 (w s(v, z)) (w s(x, z)) (w s(y, z)) htri_vx htri_vy hcyc4 with h3imm | h5cases
  · exact mkC3_xy h3imm
  have htrip : ((w s(v, z)).val, (w s(x, z)).val, (w s(y, z)).val) ∈ triples3bii := by
    have hv0 : (0 : ZMod 3).val = 0 := rfl
    have hv1 : (1 : ZMod 3).val = 1 := rfl
    have hv2 : (2 : ZMod 3).val = 2 := rfl
    rcases h5cases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      simp [triples3bii, h1, h2, h3, hv0, hv1, hv2]
  -- Key property of the 5 triples: for every p ∈ {x, y, z}, there is u_p ∈ H with 1 <= defM G U u_p and TwoPath H u_p p!
  have hH_tp : ∀ p ∈ ({x, y, z} : Finset (Fin n)), ∃ u_p ∈ H, 1 ≤ defM G U u_p ∧ TwoPath G w H u_p p := by
    have hvH : v ∈ H := by simp [H]
    have hxH : x ∈ H := by simp [H]
    have hyH : y ∈ H := by simp [H]
    have hzH : z ∈ H := by simp [H]
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases h5cases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · -- (0, 1, 1): u_p = v for all three!
      rcases hp with hp_eq | hp_eq | hp_eq
      · subst p
        refine ⟨v, hvH, by omega, Walk.cons hvx .nil, Walk.cons hvy (Walk.cons hyz (Walk.cons hxz.symm .nil)),
          by simp [hvx.ne], inSet_cons hvH (inSet_nil hxH),
          by rw [Walk.isPath_def]; simp [hyv.symm, hzv.symm, hxv.symm, hyz_ne, hxy.symm, hxz_ne.symm],
          inSet_cons hvH (inSet_cons hyH (inSet_cons hzH (inSet_nil hxH))), ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := z) (b := x), hwvx, hwvy, h2, h3]; decide
      · subst p
        refine ⟨v, hvH, by omega, Walk.cons hvy .nil, Walk.cons hvx (Walk.cons hxz (Walk.cons hyz.symm .nil)),
          by simp [hvy.ne], inSet_cons hvH (inSet_nil hyH),
          by rw [Walk.isPath_def]; simp [hxv.symm, hzv.symm, hyv.symm, hxz_ne, hxy, hyz_ne.symm],
          inSet_cons hvH (inSet_cons hxH (inSet_cons hzH (inSet_nil hyH))), ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := z) (b := y), hwvx, hwvy, h2, h3]; decide
      · subst p
        refine ⟨v, hvH, by omega, Walk.cons hvz .nil, Walk.cons hvx (Walk.cons hxz .nil),
          by simp [hvz.ne], inSet_cons hvH (inSet_nil hzH),
          by rw [Walk.isPath_def]; simp [hxv.symm, hzv.symm, hxz_ne],
          inSet_cons hvH (inSet_cons hxH (inSet_nil hzH)), ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero, hwvx, h1, h2]; decide
    · -- (1, 0, 0): u_x = y, u_y = x, u_z = x
      rcases hp with hp_eq | hp_eq | hp_eq
      · subst p
        refine ⟨y, hyH, by omega, Walk.cons hvy.symm (Walk.cons hvx .nil), Walk.cons hyz (Walk.cons hxz.symm .nil),
          by rw [Walk.isPath_def]; simp [hyv, hxy.symm, hxv.symm],
          inSet_cons hyH (inSet_cons hvH (inSet_nil hxH)),
          by rw [Walk.isPath_def]; simp [hyz_ne, hxy.symm, hxz_ne.symm],
          inSet_cons hyH (inSet_cons hzH (inSet_nil hxH)), ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := y) (b := v), Sym2.eq_swap (a := z) (b := x), hwvx, hwvy, h2, h3]; decide
      · subst p
        refine ⟨x, hxH, by omega, Walk.cons hvx.symm (Walk.cons hvy .nil), Walk.cons hxz (Walk.cons hyz.symm .nil),
          by rw [Walk.isPath_def]; simp [hxv, hxy, hyv.symm],
          inSet_cons hxH (inSet_cons hvH (inSet_nil hyH)),
          by rw [Walk.isPath_def]; simp [hxz_ne, hxy, hyz_ne.symm],
          inSet_cons hxH (inSet_cons hzH (inSet_nil hyH)), ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := x) (b := v), Sym2.eq_swap (a := z) (b := y), hwvx, hwvy, h2, h3]; decide
      · subst p
        refine ⟨x, hxH, by omega, Walk.cons hxz .nil, Walk.cons hvx.symm (Walk.cons hvz .nil),
          by simp [hxz.ne], inSet_cons hxH (inSet_nil hzH),
          by rw [Walk.isPath_def]; simp [hxv, hxz_ne, hzv.symm],
          inSet_cons hxH (inSet_cons hvH (inSet_nil hzH)), ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := x) (b := v), hwvx, h1, h2]; decide
    · -- (1, 0, 2): u_p = v for all three!
      rcases hp with hp_eq | hp_eq | hp_eq
      · subst p
        refine ⟨v, hvH, by omega, Walk.cons hvx .nil, Walk.cons hvy (Walk.cons hyz (Walk.cons hxz.symm .nil)),
          by simp [hvx.ne], inSet_cons hvH (inSet_nil hxH),
          by rw [Walk.isPath_def]; simp [hyv.symm, hzv.symm, hxv.symm, hyz_ne, hxy.symm, hxz_ne.symm],
          inSet_cons hvH (inSet_cons hyH (inSet_cons hzH (inSet_nil hxH))), ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := z) (b := x), hwvx, hwvy, h2, h3]; decide
      · subst p
        refine ⟨v, hvH, by omega, Walk.cons hvy .nil, Walk.cons hvz (Walk.cons hyz.symm .nil),
          by simp [hvy.ne], inSet_cons hvH (inSet_nil hyH),
          by rw [Walk.isPath_def]; simp [hzv.symm, hyv.symm, hyz_ne.symm],
          inSet_cons hvH (inSet_cons hzH (inSet_nil hyH)), ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := z) (b := y), hwvy, h1, h3]; decide
      · subst p
        refine ⟨v, hvH, by omega, Walk.cons hvz .nil, Walk.cons hvy (Walk.cons hyz .nil),
          by simp [hvz.ne], inSet_cons hvH (inSet_nil hzH),
          by rw [Walk.isPath_def]; simp [hyv.symm, hzv.symm, hyz_ne],
          inSet_cons hvH (inSet_cons hyH (inSet_nil hzH)), ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero, hwvy, h1, h3]; decide
    · -- (1, 2, 0): u_p = v for all three!
      rcases hp with hp_eq | hp_eq | hp_eq
      · subst p
        refine ⟨v, hvH, by omega, Walk.cons hvx .nil, Walk.cons hvz (Walk.cons hxz.symm .nil),
          by simp [hvx.ne], inSet_cons hvH (inSet_nil hxH),
          by rw [Walk.isPath_def]; simp [hzv.symm, hxv.symm, hxz_ne.symm],
          inSet_cons hvH (inSet_cons hzH (inSet_nil hxH)), ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := z) (b := x), hwvx, h1, h2]; decide
      · subst p
        refine ⟨v, hvH, by omega, Walk.cons hvy .nil, Walk.cons hvx (Walk.cons hxz (Walk.cons hyz.symm .nil)),
          by simp [hvy.ne], inSet_cons hvH (inSet_nil hyH),
          by rw [Walk.isPath_def]; simp [hxv.symm, hzv.symm, hyv.symm, hxz_ne, hxy, hyz_ne.symm],
          inSet_cons hvH (inSet_cons hxH (inSet_cons hzH (inSet_nil hyH))), ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := z) (b := y), hwvx, hwvy, h2, h3]; decide
      · subst p
        refine ⟨v, hvH, by omega, Walk.cons hvz .nil, Walk.cons hvx (Walk.cons hxz .nil),
          by simp [hvz.ne], inSet_cons hvH (inSet_nil hzH),
          by rw [Walk.isPath_def]; simp [hxv.symm, hzv.symm, hxz_ne],
          inSet_cons hvH (inSet_cons hxH (inSet_nil hzH)), ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero, hwvx, h1, h2]; decide
    · -- (2, 1, 1): u_x = v, u_y = v, u_z = x
      rcases hp with hp_eq | hp_eq | hp_eq
      · subst p
        refine ⟨v, hvH, by omega, Walk.cons hvx .nil, Walk.cons hvz (Walk.cons hxz.symm .nil),
          by simp [hvx.ne], inSet_cons hvH (inSet_nil hxH),
          by rw [Walk.isPath_def]; simp [hzv.symm, hxv.symm, hxz_ne.symm],
          inSet_cons hvH (inSet_cons hzH (inSet_nil hxH)), ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := z) (b := x), hwvx, h1, h2]; decide
      · subst p
        refine ⟨v, hvH, by omega, Walk.cons hvy .nil, Walk.cons hvz (Walk.cons hyz.symm .nil),
          by simp [hvy.ne], inSet_cons hvH (inSet_nil hyH),
          by rw [Walk.isPath_def]; simp [hzv.symm, hyv.symm, hyz_ne.symm],
          inSet_cons hvH (inSet_cons hzH (inSet_nil hyH)), ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := z) (b := y), hwvy, h1, h3]; decide
      · subst p
        refine ⟨x, hxH, by omega, Walk.cons hxz .nil, Walk.cons hvx.symm (Walk.cons hvz .nil),
          by simp [hxz.ne], inSet_cons hxH (inSet_nil hzH),
          by rw [Walk.isPath_def]; simp [hxv, hxz_ne, hzv.symm],
          inSet_cons hxH (inSet_cons hvH (inSet_nil hzH)), ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero, Sym2.eq_swap (a := x) (b := v), hwvx, h1, h2]; decide
  -- Define W = U \ H and locate unique boundary neighbors x', y', z' ∈ W!
  let W : Finset (Fin n) := U \ H
  have hWsub : W ⊆ U := sdiff_subset
  have hdisHW : Disjoint H W := disjoint_sdiff
  have hHcard : H.card = 4 := by
    rw [card_insert_of_notMem (by simp [hxv.symm, hyv.symm, hzv.symm]),
      card_insert_of_notMem (by simp [hxy, hxz_ne]), card_pair hyz_ne]
  have hno_vW : ∀ t ∈ W, ¬ G.Adj v t := fun t ht had => by
    have htH := (mem_sdiff.mp ht).2
    have hte : t ∈ U.erase v := mem_erase.mpr ⟨fun h => htH (by simp [H, h]), hWsub ht⟩
    rcases (honly_v t hte).mp had with rfl | rfl | rfl <;> exact htH (by simp [H])
  have hxf : (W.filter (G.Adj x)).card = 1 := by
    have heq : U.filter (G.Adj x) = {v, z} ∪ W.filter (G.Adj x) := by
      ext t; simp only [mem_filter, mem_union, mem_insert, mem_singleton, W, mem_sdiff, H]
      constructor
      · rintro ⟨ht, had⟩
        by_cases htv : t = v
        · exact Or.inl (Or.inl htv)
        · by_cases htz : t = z
          · exact Or.inl (Or.inr htz)
          · have hty : t ≠ y := fun h => hnxy (h ▸ had)
            exact Or.inr ⟨⟨ht, by simp [htv, htz, hty, had.ne.symm]⟩, had⟩
      · rintro ((rfl | rfl) | ⟨⟨ht, _⟩, had⟩)
        · exact ⟨hv, hvx.symm⟩
        · exact ⟨hzU, hxz⟩
        · exact ⟨ht, had⟩
    have hdj : Disjoint ({v, z} : Finset (Fin n)) (W.filter (G.Adj x)) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      have h1 := (mem_sdiff.mp (mem_filter.mp ht2).1).2
      simp only [mem_insert, mem_singleton] at ht1
      rcases ht1 with rfl | rfl <;> exact h1 (by simp [H])
    unfold degU at hdx3; rw [heq, card_union_of_disjoint hdj, card_pair hzv.symm] at hdx3; omega
  have hyf : (W.filter (G.Adj y)).card = 1 := by
    have heq : U.filter (G.Adj y) = {v, z} ∪ W.filter (G.Adj y) := by
      ext t; simp only [mem_filter, mem_union, mem_insert, mem_singleton, W, mem_sdiff, H]
      constructor
      · rintro ⟨ht, had⟩
        by_cases htv : t = v
        · exact Or.inl (Or.inl htv)
        · by_cases htz : t = z
          · exact Or.inl (Or.inr htz)
          · have htx : t ≠ x := fun h => hnxy (h ▸ had).symm
            exact Or.inr ⟨⟨ht, by simp [htv, htz, htx, had.ne.symm]⟩, had⟩
      · rintro ((rfl | rfl) | ⟨⟨ht, _⟩, had⟩)
        · exact ⟨hv, hvy.symm⟩
        · exact ⟨hzU, hyz⟩
        · exact ⟨ht, had⟩
    have hdj : Disjoint ({v, z} : Finset (Fin n)) (W.filter (G.Adj y)) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      have h1 := (mem_sdiff.mp (mem_filter.mp ht2).1).2
      simp only [mem_insert, mem_singleton] at ht1
      rcases ht1 with rfl | rfl <;> exact h1 (by simp [H])
    unfold degU at hdy3; rw [heq, card_union_of_disjoint hdj, card_pair hzv.symm] at hdy3; omega
  have hzf : (W.filter (G.Adj z)).card = 1 := by
    have heq : U.filter (G.Adj z) = {v, x, y} ∪ W.filter (G.Adj z) := by
      ext t; simp only [mem_filter, mem_union, mem_insert, mem_singleton, W, mem_sdiff, H]
      constructor
      · rintro ⟨ht, had⟩
        by_cases htv : t = v
        · exact Or.inl (Or.inl htv)
        · by_cases htx : t = x
          · exact Or.inl (Or.inr (Or.inl htx))
          · by_cases hty : t = y
            · exact Or.inl (Or.inr (Or.inr hty))
            · exact Or.inr ⟨⟨ht, by simp [htv, htx, hty, had.ne.symm]⟩, had⟩
      · rintro ((rfl | rfl | rfl) | ⟨⟨ht, _⟩, had⟩)
        · exact ⟨hv, hvz.symm⟩
        · exact ⟨hxU, hxz.symm⟩
        · exact ⟨hyU, hyz.symm⟩
        · exact ⟨ht, had⟩
    have hdj : Disjoint ({v, x, y} : Finset (Fin n)) (W.filter (G.Adj z)) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      have h1 := (mem_sdiff.mp (mem_filter.mp ht2).1).2
      simp only [mem_insert, mem_singleton] at ht1
      rcases ht1 with rfl | rfl | rfl <;> exact h1 (by simp [H])
    unfold degU at hdz4
    rw [heq, card_union_of_disjoint hdj, card_insert_of_notMem (by simp [hxv.symm, hyv.symm]),
      card_pair hxy] at hdz4
    omega
  obtain ⟨x', hx'_sing⟩ := Finset.card_eq_one.mp hxf
  obtain ⟨y', hy'_sing⟩ := Finset.card_eq_one.mp hyf
  obtain ⟨z', hz'_sing⟩ := Finset.card_eq_one.mp hzf
  obtain ⟨hx'W, hxx'⟩ := mem_filter.mp (hx'_sing ▸ mem_singleton_self x')
  obtain ⟨hy'W, hyy'⟩ := mem_filter.mp (hy'_sing ▸ mem_singleton_self y')
  obtain ⟨hz'W, hzz'⟩ := mem_filter.mp (hz'_sing ▸ mem_singleton_self z')
  have honly_xW : ∀ t ∈ W, G.Adj x t ↔ t = x' := fun t ht =>
    ⟨fun h => mem_singleton.mp (hx'_sing ▸ mem_filter.mpr ⟨ht, h⟩), fun h => h ▸ hxx'⟩
  have honly_yW : ∀ t ∈ W, G.Adj y t ↔ t = y' := fun t ht =>
    ⟨fun h => mem_singleton.mp (hy'_sing ▸ mem_filter.mpr ⟨ht, h⟩), fun h => h ▸ hyy'⟩
  have honly_zW : ∀ t ∈ W, G.Adj z t ↔ t = z' := fun t ht =>
    ⟨fun h => mem_singleton.mp (hz'_sing ▸ mem_filter.mpr ⟨ht, h⟩), fun h => h ▸ hzz'⟩
  -- Helper: any nonempty component K of W must receive at least 2 of the 3 edges (x,x'), (y,y'), (z,z')!
  have hcomp_two_hits : ∀ (K : Finset (Fin n)), K ⊆ W → K.Nonempty →
      (∀ a ∈ K, ∀ b ∈ W, b ∉ K → ¬ G.Adj a b) →
      2 ≤ (if x' ∈ K then 1 else 0) + (if y' ∈ K then 1 else 0) + (if z' ∈ K then 1 else 0) := by
    intro K hKW ⟨w0, hw0K⟩ hno_W
    by_contra hlt
    push Not at hlt
    -- Either 0 hits (K disconnected from H) or 1 hit at a single vertex s ∈ K
    have hex_s : ∃ s ∈ K, ∀ t ∈ K, t ≠ s → ∀ h ∈ H, ¬ G.Adj h t := by
      by_cases hxK : x' ∈ K
      · refine ⟨x', hxK, fun t ht hts h hh had => ?_⟩
        simp only [H, mem_insert, mem_singleton] at hh
        rcases hh with rfl | rfl | rfl | rfl
        · exact hno_vW t (hKW ht) had
        · exact hts ((honly_xW t (hKW ht)).mp had)
        · have := (honly_yW t (hKW ht)).mp had; subst this; rw [if_pos hxK, if_pos ht] at hlt; omega
        · have := (honly_zW t (hKW ht)).mp had; subst this; rw [if_pos hxK, if_pos ht] at hlt; omega
      · by_cases hyK : y' ∈ K
        · refine ⟨y', hyK, fun t ht hts h hh had => ?_⟩
          simp only [H, mem_insert, mem_singleton] at hh
          rcases hh with rfl | rfl | rfl | rfl
          · exact hno_vW t (hKW ht) had
          · have := (honly_xW t (hKW ht)).mp had; subst this; exact hxK ht
          · exact hts ((honly_yW t (hKW ht)).mp had)
          · have := (honly_zW t (hKW ht)).mp had; subst this; rw [if_pos hyK, if_pos ht] at hlt; omega
        · by_cases hzK : z' ∈ K
          · refine ⟨z', hzK, fun t ht hts h hh had => ?_⟩
            simp only [H, mem_insert, mem_singleton] at hh
            rcases hh with rfl | rfl | rfl | rfl
            · exact hno_vW t (hKW ht) had
            · have := (honly_xW t (hKW ht)).mp had; subst this; exact hxK ht
            · have := (honly_yW t (hKW ht)).mp had; subst this; exact hyK ht
            · exact hts ((honly_zW t (hKW ht)).mp had)
          · refine ⟨w0, hw0K, fun t ht _ h hh had => ?_⟩
            simp only [H, mem_insert, mem_singleton] at hh
            rcases hh with rfl | rfl | rfl | rfl
            · exact hno_vW t (hKW ht) had
            · exact hxK (((honly_xW t (hKW ht)).mp had) ▸ ht)
            · exact hyK (((honly_yW t (hKW ht)).mp had) ▸ ht)
            · exact hzK (((honly_zW t (hKW ht)).mp had) ▸ ht)
    obtain ⟨s, hsK, hno_other⟩ := hex_s
    by_cases hK1 : K = {s}
    · -- deg_U s <= 1 < 3!
      have hsub_s : U.filter (G.Adj s) ⊆ H.filter (G.Adj s) := by
        intro t ht; obtain ⟨htU, had⟩ := mem_filter.mp ht
        by_cases htH : t ∈ H
        · exact mem_filter.mpr ⟨htH, had⟩
        · have htW : t ∈ W := mem_sdiff.mpr ⟨htU, htH⟩
          by_cases htK : t ∈ K
          · rw [hK1, mem_singleton] at htK; exact (G.ne_of_adj had htK.symm).elim
          · exact (hno_W s hsK t htW htK had).elim
      have hH_le : (H.filter (G.Adj s)).card ≤ 1 := by
        have h1 : (H.filter (G.Adj s)) ⊆
            (if s = x' then {x} else ∅) ∪ (if s = y' then {y} else ∅) ∪ (if s = z' then {z} else ∅) := by
          intro h hh; obtain ⟨hhH, had⟩ := mem_filter.mp hh
          simp only [H, mem_insert, mem_singleton] at hhH
          rcases hhH with rfl | rfl | rfl | rfl
          · exact (hno_vW s (hKW hsK) had.symm).elim
          · have heq := (honly_xW s (hKW hsK)).mp had.symm; simp [heq]
          · have heq := (honly_yW s (hKW hsK)).mp had.symm; simp [heq]
          · have heq := (honly_zW s (hKW hsK)).mp had.symm; simp [heq]
        have hc := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
        have hle1 : (if s = x' then ({x} : Finset (Fin n)) else ∅).card ≤ if x' ∈ K then 1 else 0 := by
          by_cases h1' : s = x'
          · subst h1'; simp [hsK]
          · simp [h1']
        have hle2 : (if s = y' then ({y} : Finset (Fin n)) else ∅).card ≤ if y' ∈ K then 1 else 0 := by
          by_cases h1' : s = y'
          · subst h1'; simp [hsK]
          · simp [h1']
        have hle3 : (if s = z' then ({z} : Finset (Fin n)) else ∅).card ≤ if z' ∈ K then 1 else 0 := by
          by_cases h1' : s = z'
          · subst h1'; simp [hsK]
          · simp [h1']
        omega
      have h3 := hmin3 s (hWsub (hKW hsK))
      unfold degU at h3
      have := card_le_card hsub_s
      omega
    · -- K != {s}: s is a cut-vertex of U separating K.erase s from H!
      have hssub : ({s} : Finset (Fin n)) ⊂ K :=
        Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hsK, fun h => hK1 h.symm⟩
      obtain ⟨w1, hw1K, hw1s⟩ := Finset.exists_of_ssubset hssub
      have hw1s_ne : w1 ≠ s := fun h => hw1s (mem_singleton.mpr h)
      have hsnotH : s ∉ H := (mem_sdiff.mp (hKW hsK)).2
      have hcut := not_isConnSet_of_sep (G := G) (U := U.erase s) (S := K.erase s) (x := w1) (y := v)
        (mem_erase.mpr ⟨hw1s_ne, hWsub (hKW hw1K)⟩) (mem_erase.mpr ⟨hw1s_ne, hw1K⟩)
        (mem_erase.mpr ⟨fun h => hsnotH (by simp [H, h]), hv⟩)
        (fun h => (mem_sdiff.mp (hKW (mem_of_mem_erase h))).2 (by simp [H]))
        (fun a ha b hb hbnot had => by
          obtain ⟨has, haK⟩ := mem_erase.mp ha
          obtain ⟨hbs, hbU⟩ := mem_erase.mp hb
          by_cases hbH : b ∈ H
          · exact hno_other a haK has b hbH had.symm
          · have hbW : b ∈ W := mem_sdiff.mpr ⟨hbU, hbH⟩
            have hbK : b ∉ K := fun h => hbnot (mem_erase.mpr ⟨hbs, h⟩)
            exact hno_W a haK b hbW hbK had)
      exact hcut (h2conn s (hWsub (hKW hsK)))
  -- Therefore W is connected!
  have hW_conn : IsConnSet G W := by
    let K₁ := compOf G W x'
    by_cases heq : K₁ = W
    · exact heq ▸ compOf_isConnSet hx'W
    · exfalso
      have hssub : K₁ ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨compOf_subset W x', heq⟩
      obtain ⟨w1, hw1W, hw1not⟩ := Finset.exists_of_ssubset hssub
      let K₂ := compOf G W w1
      have hdj12 : Disjoint K₁ K₂ := compOf_disjoint hw1W hw1not
      have h1 := hcomp_two_hits K₁ (compOf_subset W x') ⟨x', mem_compOf_self hx'W⟩
        (fun a ha b hb hbnot => compOf_no_edge_out ha hb hbnot)
      have h2 := hcomp_two_hits K₂ (compOf_subset W w1) ⟨w1, mem_compOf_self hw1W⟩
        (fun a ha b hb hbnot => compOf_no_edge_out ha hb hbnot)
      have hnx : ¬ (x' ∈ K₁ ∧ x' ∈ K₂) := fun ⟨a, b⟩ => Finset.disjoint_left.mp hdj12 a b
      have hny : ¬ (y' ∈ K₁ ∧ y' ∈ K₂) := fun ⟨a, b⟩ => Finset.disjoint_left.mp hdj12 a b
      have hnz : ¬ (z' ∈ K₁ ∧ z' ∈ K₂) := fun ⟨a, b⟩ => Finset.disjoint_left.mp hdj12 a b
      have hle_x : (if x' ∈ K₁ then 1 else 0) + (if x' ∈ K₂ then 1 else 0) ≤ 1 := by
        by_cases ha : x' ∈ K₁ <;> by_cases hb : x' ∈ K₂
        · exact (hnx ⟨ha, hb⟩).elim
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
      have hle_y : (if y' ∈ K₁ then 1 else 0) + (if y' ∈ K₂ then 1 else 0) ≤ 1 := by
        by_cases ha : y' ∈ K₁ <;> by_cases hb : y' ∈ K₂
        · exact (hny ⟨ha, hb⟩).elim
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
      have hle_z : (if z' ∈ K₁ then 1 else 0) + (if z' ∈ K₂ then 1 else 0) ≤ 1 := by
        by_cases ha : z' ∈ K₁ <;> by_cases hb : z' ∈ K₂
        · exact (hnz ⟨ha, hb⟩).elim
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
      omega
  -- Case split on W.card = 1 vs 2 <= W.card!
  by_cases hW1 : W = {x'}
  · -- W = {x'} -> x' = y' = z' and U = {v, x, y, z, x'} -> close_step3bii_5vert!
    have hy'eq : y' = x' := mem_singleton.mp (hW1 ▸ hy'W)
    have hz'eq : z' = x' := mem_singleton.mp (hW1 ▸ hz'W)
    subst y'; subst z'
    have hx'U : x' ∈ U := hWsub hx'W
    have hx'notH : x' ∉ H := (mem_sdiff.mp hx'W).2
    have hdx'3 : degU G U x' = 3 := by
      have heq : U.filter (G.Adj x') = {x, y, z} := by
        ext t; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨htU, had⟩
          by_cases htH : t ∈ H
          · simp only [H, mem_insert, mem_singleton] at htH
            rcases htH with rfl | rfl | rfl | rfl
            · exact (hno_vW x' hx'W had.symm).elim
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · have htW : t ∈ W := mem_sdiff.mpr ⟨htU, htH⟩
            rw [hW1, mem_singleton] at htW
            exact (G.ne_of_adj had htW.symm).elim
        · rintro (rfl | rfl | rfl)
          · exact ⟨hxU, hxx'.symm⟩
          · exact ⟨hyU, hyy'.symm⟩
          · exact ⟨hzU, hzz'.symm⟩
      unfold degU; rw [heq, card_insert_of_notMem (by simp [hxy, hxz_ne]), card_pair hyz_ne]
    left
    exact close_step3bii_5vert hno hv hxU hyU hzU hx'U
      hxv.symm hyv.symm hzv.symm (fun h => hx'notH (by simp [H, h]))
      hxy hxz_ne (fun h => hx'notH (by simp [H, h]))
      hyz_ne (fun h => hx'notH (by simp [H, h])) (fun h => hx'notH (by simp [H, h]))
      hvx hvy hvz hxz hyz hxx' hyy' hzz' hwvx hwvy htrip
      (by omega) (by omega) (by omega) (by unfold defM; rw [hdx'3])
  · -- 2 <= W.card! Then NOT (x' = y' ∧ x' = z'), else x' is a cut-vertex of U!
    have hnot_all_eq : ¬ (x' = y' ∧ x' = z') := by
      rintro ⟨h1, h2⟩
      have hssub : ({x'} : Finset (Fin n)) ⊂ W :=
        Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hx'W, fun h => hW1 h.symm⟩
      obtain ⟨w1, hw1W, hw1x'⟩ := Finset.exists_of_ssubset hssub
      have hw1x'_ne : w1 ≠ x' := fun h => hw1x' (mem_singleton.mpr h)
      have hx'notH : x' ∉ H := (mem_sdiff.mp hx'W).2
      have hcut := not_isConnSet_of_sep (G := G) (U := U.erase x') (S := H) (x := v) (y := w1)
        (mem_erase.mpr ⟨fun h => hx'notH (by simp [H, h]), hv⟩) (by simp [H])
        (mem_erase.mpr ⟨hw1x'_ne, hWsub hw1W⟩) (mem_sdiff.mp hw1W).2
        (fun a ha b hb hbnot had => by
          have hbW : b ∈ W := mem_sdiff.mpr ⟨mem_of_mem_erase hb, hbnot⟩
          have hbx' : b ≠ x' := ne_of_mem_erase hb
          simp only [H, mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · exact hno_vW b hbW had
          · exact hbx' ((honly_xW b hbW).mp had)
          · exact hbx' (((honly_yW b hbW).mp had).trans h1.symm)
          · exact hbx' (((honly_zW b hbW).mp had).trans h2.symm))
      exact hcut (h2conn x' (hWsub hx'W))
    -- Degree formula on W: degU G U t = degU G W t + k(t), where k(t) = [t=x'] + [t=y'] + [t=z'] <= 2
    let k : Fin n → ℕ := fun t => (if t = x' then 1 else 0) + (if t = y' then 1 else 0) + (if t = z' then 1 else 0)
    have hk_le2 : ∀ t : Fin n, k t ≤ 2 := by
      intro t; simp only [k]; split_ifs with h1 h2 h3
      · exact (hnot_all_eq ⟨h1.symm.trans h2, h1.symm.trans h3⟩).elim
      all_goals omega
    have hdegW : ∀ t ∈ W, degU G U t = degU G W t + k t := by
      intro t htW
      have heq : U.filter (G.Adj t) = W.filter (G.Adj t) ∪ H.filter (G.Adj t) := by
        ext u; simp only [mem_filter, mem_union, W, mem_sdiff]
        constructor
        · rintro ⟨hu, had⟩
          by_cases huH : u ∈ H
          · exact Or.inr ⟨huH, had⟩
          · exact Or.inl ⟨⟨hu, huH⟩, had⟩
        · rintro (⟨⟨hu, _⟩, had⟩ | ⟨huH, had⟩)
          · exact ⟨hu, had⟩
          · exact ⟨hHsub huH, had⟩
      have hdj : Disjoint (W.filter (G.Adj t)) (H.filter (G.Adj t)) :=
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisHW.symm
      unfold degU; rw [heq, card_union_of_disjoint hdj]
      have hH_eq : H.filter (G.Adj t) =
          (if t = x' then {x} else ∅) ∪ (if t = y' then {y} else ∅) ∪ (if t = z' then {z} else ∅) := by
        ext u; simp only [mem_filter, mem_union, H, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, had⟩
          · exact (hno_vW t htW had.symm).elim
          · left; left; simp [(honly_xW t htW).mp had.symm]
          · left; right; simp [(honly_yW t htW).mp had.symm]
          · right; simp [(honly_zW t htW).mp had.symm]
        · intro hu
          rcases hu with (hu1 | hu2) | hu3
          · split_ifs at hu1 with h1
            · rw [mem_singleton] at hu1; subst hu1; exact ⟨Or.inr (Or.inl rfl), (h1 ▸ hxx').symm⟩
            · simp at hu1
          · split_ifs at hu2 with h2
            · rw [mem_singleton] at hu2; subst hu2; exact ⟨Or.inr (Or.inr (Or.inl rfl)), (h2 ▸ hyy').symm⟩
            · simp at hu2
          · split_ifs at hu3 with h3
            · rw [mem_singleton] at hu3; subst hu3; exact ⟨Or.inr (Or.inr (Or.inr rfl)), (h3 ▸ hzz').symm⟩
            · simp at hu3
      have hdj12 : Disjoint (if t = x' then ({x} : Finset (Fin n)) else ∅)
          (if t = y' then {y} else ∅) := by split_ifs <;> simp [hxy]
      have hdj123 : Disjoint ((if t = x' then ({x} : Finset (Fin n)) else ∅) ∪ (if t = y' then {y} else ∅))
          (if t = z' then {z} else ∅) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        have huz : u = z := by
          split_ifs at hu2
          · exact mem_singleton.mp hu2
          · exact (notMem_empty u hu2).elim
        have huxy : u = x ∨ u = y := by
          rcases mem_union.mp hu1 with h1 | h2
          · split_ifs at h1
            · exact Or.inl (mem_singleton.mp h1)
            · exact (notMem_empty u h1).elim
          · split_ifs at h2
            · exact Or.inr (mem_singleton.mp h2)
            · exact (notMem_empty u h2).elim
        rcases huxy with rfl | rfl
        · exact hxz_ne huz
        · exact hyz_ne huz
      rw [hH_eq, card_union_of_disjoint hdj123, card_union_of_disjoint hdj12]
      have hc1 : (if t = x' then ({x} : Finset (Fin n)) else ∅).card = if t = x' then 1 else 0 := by split_ifs <;> simp
      have hc2 : (if t = y' then ({y} : Finset (Fin n)) else ∅).card = if t = y' then 1 else 0 := by split_ifs <;> simp
      have hc3 : (if t = z' then ({z} : Finset (Fin n)) else ∅).card = if t = z' then 1 else 0 := by split_ifs <;> simp
      rw [hc1, hc2, hc3]
    have hk_sum_ne : ∀ w₁ w₂ : Fin n, w₁ ≠ w₂ → k w₁ + k w₂ ≤ 3 := by
      intro w₁ w₂ hne; simp only [k]
      have hx_le : (if w₁ = x' then 1 else 0) + (if w₂ = x' then 1 else 0) ≤ 1 := by
        by_cases h1 : w₁ = x' <;> by_cases h2 : w₂ = x'
        · exact (hne (h1.trans h2.symm)).elim
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      have hy_le : (if w₁ = y' then 1 else 0) + (if w₂ = y' then 1 else 0) ≤ 1 := by
        by_cases h1 : w₁ = y' <;> by_cases h2 : w₂ = y'
        · exact (hne (h1.trans h2.symm)).elim
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      have hz_le : (if w₁ = z' then 1 else 0) + (if w₂ = z' then 1 else 0) ≤ 1 := by
        by_cases h1 : w₁ = z' <;> by_cases h2 : w₂ = z'
        · exact (hne (h1.trans h2.symm)).elim
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      omega
    -- Helper: if 1 <= k t, then t has an adjacent p ∈ {x, y, z} with u_p ∈ H (1 <= defM G U u_p) and TwoPath H u_p p!
    have hhit_H : ∀ t ∈ W, 1 ≤ k t → ∃ p ∈ H, ∃ u_p ∈ H, 1 ≤ defM G U u_p ∧ G.Adj p t ∧ TwoPath G w H u_p p := by
      intro t _ hkt
      have hor : t = x' ∨ t = y' ∨ t = z' := by
        by_contra hnot; push Not at hnot
        simp only [k, hnot.1, hnot.2.1, hnot.2.2, ↓reduceIte] at hkt; omega
      rcases hor with rfl | rfl | rfl
      · obtain ⟨u_p, huH, hm, htp⟩ := hH_tp x (by simp)
        exact ⟨x, by simp [H], u_p, huH, hm, hxx', htp⟩
      · obtain ⟨u_p, huH, hm, htp⟩ := hH_tp y (by simp)
        exact ⟨y, by simp [H], u_p, huH, hm, hyy', htp⟩
      · obtain ⟨u_p, huH, hm, htp⟩ := hH_tp z (by simp)
        exact ⟨z, by simp [H], u_p, huH, hm, hzz', htp⟩
    -- Helper: H is connected
    have hH_conn : IsConnSet G H := by
      have hvH : v ∈ H := by simp [H]
      have hxH : x ∈ H := by simp [H]
      have hyH : y ∈ H := by simp [H]
      have hzH : z ∈ H := by simp [H]
      have to_v : ∀ t ∈ H, ∃ r : G.Walk t v, r.IsPath ∧ InSet H r := by
        intro t ht; simp only [H, mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact ⟨Walk.nil, Walk.IsPath.nil, inSet_nil hvH⟩
        · exact ⟨Walk.cons hvx.symm .nil, by simp [hvx.ne.symm], inSet_cons hxH (inSet_nil hvH)⟩
        · exact ⟨Walk.cons hvy.symm .nil, by simp [hvy.ne.symm], inSet_cons hyH (inSet_nil hvH)⟩
        · exact ⟨Walk.cons hvz.symm .nil, by simp [hvz.ne.symm], inSet_cons hzH (inSet_nil hvH)⟩
      refine ⟨⟨v, hvH⟩, fun a ha b hb => ?_⟩
      obtain ⟨r1, _, hi1⟩ := to_v a ha
      obtain ⟨r2, _, hi2⟩ := to_v b hb
      exact exists_isPath_of_inSet (r1.append r2.reverse) (inSet_append hi1 (inSet_reverse hi2))
    -- Apply IH to W!
    have hWlt : W.card < U.card := by
      rw [card_sdiff_of_subset hHsub, hHcard]
      have : 4 ≤ U.card := hHcard ▸ card_le_card hHsub
      omega
    rcases ih W hWlt hW_conn with
        (hAw | hBw | hC2w | hC3w) | ⟨cw, ck, Vcore, f, tail, hcore, hnd, hdis, hW_eq, hedg⟩
    · -- ConfigA on W: impossible (degU G W t = degU G U t - k t >= 3 - 2 = 1)
      exfalso; obtain ⟨t, htW, h4⟩ := hAw
      have hd := hdegW t htW; have h3 := hmin3 t (hWsub htW); have hk2 := hk_le2 t
      unfold defM at h4; omega
    · -- ConfigB on W: impossible (3 <= defM G W t forces k t = 2, impossible for two distinct vertices!)
      exfalso; obtain ⟨w₁, hw1W, w₂, hw2W, hne, h31, h32⟩ := hBw
      have hd1 := hdegW w₁ hw1W; have hd2 := hdegW w₂ hw2W
      have h3_1 := hmin3 w₁ (hWsub hw1W); have h3_2 := hmin3 w₂ (hWsub hw2W)
      have hks := hk_sum_ne w₁ w₂ hne
      unfold defM at h31 h32; omega
    · -- ConfigC2 on W: k(w1) + k(w2) <= 3 and both >= 1, so one has k = 1 (defM_U = 1), glue with other!
      obtain ⟨w₁, hw1W, w₂, hw2W, hne, h21, h22, htpW⟩ := hC2w
      have hd1 := hdegW w₁ hw1W; have hd2 := hdegW w₂ hw2W
      have h3_1 := hmin3 w₁ (hWsub hw1W); have h3_2 := hmin3 w₂ (hWsub hw2W)
      have hks := hk_sum_ne w₁ w₂ hne
      have hk1 : 1 ≤ k w₁ := by unfold defM at h21; omega
      have hk2 : 1 ≤ k w₂ := by unfold defM at h22; omega
      by_cases h1 : k w₁ ≤ 1
      · have hm1U : 1 ≤ defM G U w₁ := by unfold defM at h21 ⊢; omega
        obtain ⟨p, hpH, u_p, huH, hmu, hpw2, htpH⟩ := hhit_H w₂ hw2W hk2
        exact Or.inl (Or.inr (Or.inr (Or.inr (glue_disjoint_edge_C3 hHsub hWsub hdisHW huH hpH hw2W hw1W
          hmu hm1U hpw2 htpH (twoPath_symm htpW)))))
      · have h2 : k w₂ ≤ 1 := by omega
        have hm2U : 1 ≤ defM G U w₂ := by unfold defM at h22 ⊢; omega
        obtain ⟨p, hpH, u_p, huH, hmu, hpw1, htpH⟩ := hhit_H w₁ hw1W hk1
        exact Or.inl (Or.inr (Or.inr (Or.inr (glue_disjoint_edge_C3 hHsub hWsub hdisHW huH hpH hw1W hw2W
          hmu hm2U hpw1 htpH htpW))))
    · -- ConfigC3 on W!
      obtain ⟨w₁, hw1W, w₂, hw2W, hne, h11, h12, htpW⟩ := hC3w
      by_cases h1U : 1 ≤ defM G U w₁
      · by_cases h2U : 1 ≤ defM G U w₂
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨w₁, hWsub hw1W, w₂, hWsub hw2W, hne, h1U, h2U,
            threePath_mono hWsub htpW⟩)))
        · have hk2 : 1 ≤ k w₂ := by have := hdegW w₂ hw2W; unfold defM at h12 h2U; omega
          obtain ⟨p, hpH, u_p, huH, hmu, hpw2, htpH⟩ := hhit_H w₂ hw2W hk2
          obtain ⟨r, _, hr, hir, _, _, _⟩ := htpH
          left; right; right; right
          refine ⟨u_p, hHsub huH, w₁, hWsub hw1W, fun h => Finset.disjoint_left.mp hdisHW huH (h ▸ hw1W),
            hmu, h1U, fun t => ?_⟩
          obtain ⟨q, hq, hiq, hqw⟩ := (threePath_symm htpW) (t - walkWeight w r - w s(p, w₂))
          have hr_inU : InSet U r := inSet_mono hHsub hir
          have hq_inU : InSet U q := inSet_mono hWsub hiq
          have hp_not_q : p ∉ q.support := fun h => Finset.disjoint_left.mp hdisHW hpH (hiq p h)
          have hcons : (Walk.cons hpw2 q).IsPath := hq.cons hp_not_q
          have happ : (r.append (Walk.cons hpw2 q)).IsPath := by
            refine isPath_append_of_inter hr hcons (fun s hs1 hs2 => ?_)
            rw [Walk.support_cons, List.mem_cons] at hs2
            rcases hs2 with rfl | hs2'
            · rfl
            · exact (Finset.disjoint_left.mp hdisHW (hir s hs1) (hiq s hs2')).elim
          refine ⟨r.append (Walk.cons hpw2 q), happ, inSet_append hr_inU (inSet_cons (hHsub hpH) hq_inU), ?_⟩
          rw [walkWeight_append, walkWeight_cons, hqw]; ring
      · have hk1 : 1 ≤ k w₁ := by have := hdegW w₁ hw1W; unfold defM at h11 h1U; omega
        by_cases h2U : 1 ≤ defM G U w₂
        · obtain ⟨p, hpH, u_p, huH, hmu, hpw1, htpH⟩ := hhit_H w₁ hw1W hk1
          obtain ⟨r, _, hr, hir, _, _, _⟩ := htpH
          left; right; right; right
          refine ⟨u_p, hHsub huH, w₂, hWsub hw2W, fun h => Finset.disjoint_left.mp hdisHW huH (h ▸ hw2W),
            hmu, h2U, fun t => ?_⟩
          obtain ⟨q, hq, hiq, hqw⟩ := htpW (t - walkWeight w r - w s(p, w₁))
          have hr_inU : InSet U r := inSet_mono hHsub hir
          have hq_inU : InSet U q := inSet_mono hWsub hiq
          have hp_not_q : p ∉ q.support := fun h => Finset.disjoint_left.mp hdisHW hpH (hiq p h)
          have hcons : (Walk.cons hpw1 q).IsPath := hq.cons hp_not_q
          have happ : (r.append (Walk.cons hpw1 q)).IsPath := by
            refine isPath_append_of_inter hr hcons (fun s hs1 hs2 => ?_)
            rw [Walk.support_cons, List.mem_cons] at hs2
            rcases hs2 with rfl | hs2'
            · rfl
            · exact (Finset.disjoint_left.mp hdisHW (hir s hs1) (hiq s hs2')).elim
          refine ⟨r.append (Walk.cons hpw1 q), happ, inSet_append hr_inU (inSet_cons (hHsub hpH) hq_inU), ?_⟩
          rw [walkWeight_append, walkWeight_cons, hqw]; ring
        · -- Both defM G U w1 = 0 and defM G U w2 = 0 -> both hit H at distinct p1 != p2 -> 0-sum cycle!
          exfalso
          have hk2 : 1 ≤ k w₂ := by have := hdegW w₂ hw2W; unfold defM at h12 h2U; omega
          obtain ⟨p₁, hp1H, _, _, _, hp1w1, _⟩ := hhit_H w₁ hw1W hk1
          obtain ⟨p₂, hp2H, _, _, _, hp2w2, _⟩ := hhit_H w₂ hw2W hk2
          have hp1p2 : p₁ ≠ p₂ := by
            intro heq; subst heq
            simp only [H, mem_insert, mem_singleton] at hp1H
            rcases hp1H with rfl | rfl | rfl | rfl
            · exact hno_vW w₁ hw1W hp1w1
            · exact hne (((honly_xW w₁ hw1W).mp hp1w1).trans ((honly_xW w₂ hw2W).mp hp2w2).symm)
            · exact hne (((honly_yW w₁ hw1W).mp hp1w1).trans ((honly_yW w₂ hw2W).mp hp2w2).symm)
            · exact hne (((honly_zW w₁ hw1W).mp hp1w1).trans ((honly_zW w₂ hw2W).mp hp2w2).symm)
          obtain ⟨rH, hrH, hirH⟩ := hH_conn.2 p₁ hp1H p₂ hp2H
          obtain ⟨qW, hqW, hiqW, hqw⟩ := (threePath_symm htpW) (-(walkWeight w rH + w s(p₂, w₂) + w s(w₁, p₁)))
          have hp2_not : p₂ ∉ qW.support := fun h => Finset.disjoint_left.mp hdisHW hp2H (hiqW p₂ h)
          have hp1_not : p₁ ∉ (Walk.cons hp2w2 qW).support := by
            rw [Walk.support_cons, List.mem_cons]; push Not
            exact ⟨hp1p2, fun h => Finset.disjoint_left.mp hdisHW hp1H (hiqW p₁ h)⟩
          have hq_ext : ((Walk.cons hp2w2 qW).append (Walk.cons hp1w1.symm .nil)).IsPath := by
            refine isPath_append_of_inter (hqW.cons hp2_not) (by simp [hp1w1.ne.symm]) (fun s hs1 hs2 => ?_)
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hs2
            rcases hs2 with rfl | rfl
            · rfl
            · exact (hp1_not hs1).elim
          have hlen2 : 2 ≤ ((Walk.cons hp2w2 qW).append (Walk.cons hp1w1.symm .nil)).length := by
            rw [Walk.length_append, Walk.length_cons, Walk.length_cons, Walk.length_nil]; omega
          have hinter : ∀ s ∈ rH.support, s ∈ ((Walk.cons hp2w2 qW).append (Walk.cons hp1w1.symm .nil)).support →
              s = p₁ ∨ s = p₂ := by
            intro s hs1 hs2
            rcases mem_support_append_iff'.mp hs2 with h1 | h2
            · rw [Walk.support_cons, List.mem_cons] at h1
              rcases h1 with rfl | h1'
              · exact Or.inr rfl
              · exact (Finset.disjoint_left.mp hdisHW (hirH s hs1) (hiqW s h1')).elim
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl
              · exact (Finset.disjoint_left.mp hdisHW (hirH s hs1) hw1W).elim
              · exact Or.inl rfl
          have hcyc := isCycle_of_two_paths hrH hq_ext hinter (Or.inr hlen2)
          apply hno p₁ (rH.append ((Walk.cons hp2w2 qW).append (Walk.cons hp1w1.symm .nil))) hcyc
          rw [walkWeight_append, walkWeight_append, walkWeight_cons, walkWeight_cons, walkWeight_nil, add_zero, hqw]
          ring
    · -- ConfigCorePendant on W! Always find w1 ∈ {x', y', z'}, w2 ∈ Vcore \ {x', y', z'} (avoiding diamond {0,1}
      -- and f rootIdx if tail != []), get TwoPath W w1 w2, and glue with TwoPath H u_p p + (p, w1) -> ConfigC3!
      have hVsubW : Vcore ⊆ W := by rw [hW_eq]; exact subset_union_left
      have hcore_deg_le3 : ∀ i : Fin ck.size, ck.deg i.val ≤ 3 := by
        cases ck <;> intro i <;> fin_cases i <;> decide
      have hex_pair : ∃ w₁ ∈ W, ∃ w₂ ∈ W, 1 ≤ k w₁ ∧ 1 ≤ defM G U w₂ ∧ TwoPath G w W w₁ w₂ := by
        cases tail with
        | nil =>
          have hWV : W = Vcore := by simpa using hW_eq
          have hVcard4 : 4 ≤ Vcore.card := by rw [isCore_card hcore]; cases ck <;> decide
          have h3_le : ({x', y', z'} : Finset (Fin n)).card ≤ 3 :=
            (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
          have hne_sdiff : (Vcore \ ({x', y', z'} : Finset (Fin n))).Nonempty := by
            rw [← card_pos]
            have := card_sdiff_add_card_inter Vcore ({x', y', z'} : Finset (Fin n))
            have := card_le_card (inter_subset_right (s₁ := Vcore) (s₂ := ({x', y', z'} : Finset (Fin n))))
            omega
          obtain ⟨w₂, hw2⟩ := hne_sdiff
          obtain ⟨hw2V, hw2not⟩ := mem_sdiff.mp hw2
          have hkw2 : k w₂ = 0 := by
            simp only [mem_insert, mem_singleton, not_or] at hw2not
            simp [k, hw2not.1, hw2not.2.1, hw2not.2.2]
          obtain ⟨i₂, -, rfl⟩ := mem_image.mp (hcore.2.2.1 ▸ hw2V)
          have hdw2W : degU G W (f i₂) ≤ 3 := by
            rw [hWV, isCore_degU hcore i₂]; exact hcore_deg_le3 i₂
          have hmw2 : 1 ≤ defM G U (f i₂) := by
            have := hdegW (f i₂) (hVsubW hw2V); rw [hkw2, add_zero] at this
            unfold defM; omega
          -- Since ¬ (x' = y' ∧ x' = z'), pick two distinct boundary vertices wA != wB in {x', y', z'}
          have htwo : ∃ wA wB : Fin n, wA ∈ W ∧ wB ∈ W ∧ 1 ≤ k wA ∧ 1 ≤ k wB ∧ wA ≠ wB := by
            by_cases hxy' : x' = y'
            · have hxz' : x' ≠ z' := fun h => hnot_all_eq ⟨hxy', h⟩
              exact ⟨x', z', hx'W, hz'W, by simp only [k]; split_ifs <;> omega, by simp only [k]; split_ifs <;> omega, hxz'⟩
            · exact ⟨x', y', hx'W, hy'W, by simp only [k]; split_ifs <;> omega, by simp only [k]; split_ifs <;> omega, hxy'⟩
          obtain ⟨wA, wB, hwAW, hwBW, hkA, hkB, hAB⟩ := htwo
          obtain ⟨iA, -, hfiA⟩ := mem_image.mp (hcore.2.2.1 ▸ (hWV ▸ hwAW))
          obtain ⟨iB, -, hfiB⟩ := mem_image.mp (hcore.2.2.1 ▸ (hWV ▸ hwBW))
          have hiAB : iA ≠ iB := fun h => hAB (hfiA.symm.trans (congrArg f h |>.trans hfiB))
          have hiA2 : iA ≠ i₂ := fun h => by
            have := hfiA.symm.trans (congrArg f h); rw [this] at hkA; omega
          have hiB2 : iB ≠ i₂ := fun h => by
            have := hfiB.symm.trans (congrArg f h); rw [this] at hkB; omega
          by_cases hbadA : ck = .diamond ∧ ((iA.val = 0 ∧ i₂.val = 1) ∨ (iA.val = 1 ∧ i₂.val = 0))
          · have hgoodB : ¬ (ck = .diamond ∧ ((iB.val = 0 ∧ i₂.val = 1) ∨ (iB.val = 1 ∧ i₂.val = 0))) := by
              rintro ⟨_, hB | hB⟩
              · rcases hbadA.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact hiAB (Fin.ext (h1.trans hB.1.symm))
                · omega
              · rcases hbadA.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · omega
                · exact hiAB (Fin.ext (h1.trans hB.1.symm))
            exact ⟨wB, hwBW, f i₂, hVsubW hw2V, hkB, hmw2,
              hfiB ▸ twoPath_mono hVsubW (core_pair_twoPath hcore hiB2 hgoodB)⟩
          · exact ⟨wA, hwAW, f i₂, hVsubW hw2V, hkA, hmw2,
              hfiA ▸ twoPath_mono hVsubW (core_pair_twoPath hcore hiA2 hbadA)⟩
        | cons t1 rest =>
          obtain ⟨pre, pL, htail⟩ := list_split_last (t1 :: rest) (List.cons_ne_nil _ _)
          rw [htail] at hnd hdis hW_eq hedg
          have hpL_t : pL ∈ pre ++ [pL] := by simp
          have hpL_W : pL ∈ W := hW_eq ▸ mem_union_right _ (List.mem_toFinset.mpr hpL_t)
          have hd_pL := corePendant_degU_last hcore hnd hdis hW_eq hedg
          have hkpL : 2 ≤ k pL := by
            have := hdegW pL hpL_W; have := hmin3 pL (hWsub hpL_W); omega
          have hpL_notV : pL ∉ Vcore := hdis pL hpL_t
          have hhit_V_le1 : ∀ a b : Fin n, a ∈ Vcore → b ∈ Vcore → a ≠ b →
              ¬ (a ∈ ({x', y', z'} : Finset (Fin n)) ∧ b ∈ ({x', y', z'} : Finset (Fin n))) := by
            rintro a b haV hbV hab ⟨ha3, hb3⟩
            have hapL : a ≠ pL := fun h => hpL_notV (h ▸ haV)
            have hbpL : b ≠ pL := fun h => hpL_notV (h ▸ hbV)
            simp only [mem_insert, mem_singleton] at ha3 hb3
            simp only [k] at hkpL
            have hlt : (if pL = x' then 1 else 0) + (if pL = y' then 1 else 0) + (if pL = z' then 1 else 0) ≤ 1 := by
              rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with h1 | h1 | h1 <;>
                first | exact (hab h1.symm).elim | (subst h1; simp only [hapL.symm, hbpL.symm, ↓reduceIte]; split_ifs <;> omega)
            omega
          -- Pick from f 2, f 3 ∈ Vcore (neither is 0=rootIdx nor 1, so NEVER a diamond {0,1} pair!)
          have h2lt : 2 < ck.size := by cases ck <;> decide
          have h3lt : 3 < ck.size := by cases ck <;> decide
          let j2 : Fin ck.size := ⟨2, h2lt⟩
          let j3 : Fin ck.size := ⟨3, h3lt⟩
          have hf23 : f j2 ≠ f j3 := fun h => by
            have := congrArg Fin.val (hcore.2.1 h); simp [j2, j3] at this
          have hex_i : ∃ i : Fin ck.size, 2 ≤ i.val ∧ f i ∉ ({x', y', z'} : Finset (Fin n)) := by
            by_cases h2m : f j2 ∈ ({x', y', z'} : Finset (Fin n))
            · exact ⟨j3, by simp [j3], fun h3m => hhit_V_le1 (f j2) (f j3) (isCore_mem hcore j2) (isCore_mem hcore j3) hf23 ⟨h2m, h3m⟩⟩
            · exact ⟨j2, by simp [j2], h2m⟩
          obtain ⟨i₂, hi2_ge2, hi2_not⟩ := hex_i
          have hi2_ne : i₂ ≠ ck.rootIdx := fun h => by have := congrArg Fin.val h; simp [CoreKind.rootIdx] at this; omega
          have hw2V : f i₂ ∈ Vcore := isCore_mem hcore i₂
          have hkw2 : k (f i₂) = 0 := by
            simp only [mem_insert, mem_singleton, not_or] at hi2_not
            simp [k, hi2_not.1, hi2_not.2.1, hi2_not.2.2]
          have hdw2W : degU G W (f i₂) ≤ 3 := by
            have hd := corePendant_degU_core hcore hnd hdis hW_eq hedg i₂
            rw [if_neg (by simp [hi2_ne]), add_zero] at hd
            rw [hd]; exact hcore_deg_le3 i₂
          have hmw2 : 1 ≤ defM G U (f i₂) := by
            have := hdegW (f i₂) (hVsubW hw2V); rw [hkw2, add_zero] at this
            unfold defM; omega
          refine ⟨x', hx'W, f i₂, hVsubW hw2V, by simp only [k]; split_ifs <;> omega, hmw2, ?_⟩
          by_cases hx'V : x' ∈ Vcore
          · obtain ⟨ix', -, hfix'⟩ := mem_image.mp (hcore.2.2.1 ▸ hx'V)
            have hne_ix' : ix' ≠ i₂ := fun h => hi2_not (by simp [← hfix', h])
            have hnd_x' : ¬ (ck = .diamond ∧ ((ix'.val = 0 ∧ i₂.val = 1) ∨ (ix'.val = 1 ∧ i₂.val = 0))) := by
              rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> omega
            exact hfix' ▸ twoPath_mono hVsubW (core_pair_twoPath hcore hne_ix' hnd_x')
          · have hx't : x' ∈ pre ++ [pL] := by
              rw [hW_eq, mem_union] at hx'W
              exact List.mem_toFinset.mp (hx'W.resolve_left hx'V)
            obtain ⟨pref, suff, hsplit⟩ := List.append_of_mem hx't
            have hpre_eq : f ck.rootIdx :: (pre ++ [pL]) = (f ck.rootIdx :: pref) ++ x' :: suff := by
              simp [hsplit]
            obtain ⟨r_rx, hr_path, _, hr_sup⟩ :=
              corePendant_tail_walk hcore hnd hdis hW_eq hedg (Or.inr ⟨suff, hpre_eq⟩)
            have hnd_r : ¬ (ck = .diamond ∧ ((ck.rootIdx.val = 0 ∧ i₂.val = 1) ∨ (ck.rootIdx.val = 1 ∧ i₂.val = 0))) := by
              rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> omega
            have htp_core := core_pair_twoPath hcore hi2_ne.symm hnd_r
            have hr_rev_in : InSet (insert (f ck.rootIdx) (pre ++ [pL]).toFinset) r_rx.reverse := by
              intro s hs
              rw [Walk.support_reverse, List.mem_reverse, hr_sup] at hs
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with (rfl | hs') | rfl
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (List.mem_toFinset.mpr (by rw [hsplit]; exact List.mem_append_left _ hs'))
              · exact mem_insert_of_mem (List.mem_toFinset.mpr hx't)
            refine twoPath_append_path
              (A := insert (f ck.rootIdx) (pre ++ [pL]).toFinset) (B := Vcore)
              (insert_subset (hVsubW (isCore_mem hcore ck.rootIdx)) (by rw [hW_eq]; exact subset_union_right))
              hVsubW
              (fun s hs1 hs2 => by
                rcases mem_insert.mp hs1 with rfl | hst
                · rfl
                · exact (hdis s (List.mem_toFinset.mp hst) hs2).elim)
              r_rx.reverse hr_path.reverse hr_rev_in htp_core
      obtain ⟨w₁, hw1W, w₂, hw2W, hkw1, hmw2, htpW⟩ := hex_pair
      obtain ⟨p, hpH, u_p, hupH, hmup, hpw1, htpH⟩ := hhit_H w₁ hw1W hkw1
      exact Or.inl (Or.inr (Or.inr (Or.inr (glue_disjoint_edge_C3 hHsub hWsub hdisHW hupH hpH
        hw1W hw2W hmup hmw2 hpw1 htpH htpW))))

-- Combined StalledC2 deg-3 discharge!
private lemma stalled_deg3_discharge {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ZMod 3}
    {U : Finset (Fin n)} {v : Fin n}
    (hno : NoZeroCycle G w) (h2conn : IsTwoConn G U) (hmin3 : ∀ u ∈ U, 3 ≤ degU G U u)
    (hv : v ∈ U) (hmax : ∀ u ∈ U, defM G U u ≤ defM G U v)
    (hst : StalledC2 G w (U.erase v) v (defM G U))
    (ih_all : ∀ (G' : SimpleGraph (Fin n)) (w' : Sym2 (Fin n) → ZMod 3) (U' : Finset (Fin n)),
      U'.card < U.card → NoZeroCycle G' w' → IsConnSet G' U' → FiveState G' w' U' (defM G' U')) :
    FiveState G w U (defM G U) := by
  let C := U.erase v
  obtain ⟨x, hx, y, hy, hxy, hvx, hvy, hmx1, hmy1, c, hcne, hwvx, hwvy, _, _⟩ := hst
  have hxU : x ∈ U := mem_of_mem_erase hx
  have hyU : y ∈ U := mem_of_mem_erase hy
  have hdv3 : degU G U v = 3 := by
    have h1 := hmax x hxU
    have h3 := hmin3 v hv
    unfold defM at hmx1 h1; omega
  have hdx3 : degU G U x = 3 := by have := hmin3 x hxU; unfold defM at hmx1; omega
  have hdy3 : degU G U y = 3 := by have := hmin3 y hyU; unfold defM at hmy1; omega
  -- Locate the unique 3rd neighbor z of v in C!
  have hfilt_sub : ({x, y} : Finset (Fin n)) ⊆ U.filter (G.Adj v) := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_filter.mpr ⟨hxU, hvx⟩
    · exact mem_filter.mpr ⟨hyU, hvy⟩
  have hz_card : (U.filter (G.Adj v) \ {x, y}).card = 1 := by
    rw [card_sdiff_of_subset hfilt_sub, card_pair hxy]; unfold degU at hdv3; omega
  obtain ⟨z, hz_sing⟩ := Finset.card_eq_one.mp hz_card
  have hz_mem := hz_sing ▸ mem_singleton_self z
  obtain ⟨hzf, hznot⟩ := mem_sdiff.mp hz_mem
  obtain ⟨hzU, hvz⟩ := mem_filter.mp hzf
  simp only [mem_insert, mem_singleton, not_or] at hznot
  have hxz_ne : x ≠ z := Ne.symm hznot.1
  have hyz_ne : y ≠ z := Ne.symm hznot.2
  have hz : z ∈ C := mem_erase.mpr ⟨hvz.ne.symm, hzU⟩
  have honly_v : ∀ u ∈ C, G.Adj v u ↔ u = x ∨ u = y ∨ u = z := by
    intro u hu
    constructor
    · intro hvu
      by_cases hux : u = x
      · exact Or.inl hux
      · by_cases huy : u = y
        · exact Or.inr (Or.inl huy)
        · right; right
          have hm : u ∈ U.filter (G.Adj v) \ {x, y} :=
            mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_of_mem_erase hu, hvu⟩, by simp [hux, huy]⟩
          exact mem_singleton.mp (hz_sing ▸ hm)
    · rintro (rfl | rfl | rfl) <;> assumption
  -- Check non-adjacent pairs (y, z) and (x, z) first (Step 3b-i)!
  by_cases hyz : G.Adj y z
  · by_cases hxz : G.Adj x z
    · -- Both G.Adj x z and G.Adj y z hold! Normalize c = 1 (using fiveState_neg if c = 2)
      have norm_one : ∀ (w₀ : Sym2 (Fin n) → ZMod 3),
          NoZeroCycle G w₀ → w₀ s(v, x) = 1 → w₀ s(v, y) = 1 → FiveState G w₀ U (defM G U) := by
        intro w₀ hno₀ hwvx₀ hwvy₀
        by_cases haxy : G.Adj x y
        · -- Case 3b-K4: U = {x, y, z, v}!
          let H4 : Finset (Fin n) := {x, y, z, v}
          have hH4sub : H4 ⊆ U := by
            intro t ht; simp only [H4, mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl | rfl | rfl <;> assumption
          have hU_eq : U = H4 := by
            by_contra hne
            have hssub : H4 ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hH4sub, fun h => hne h.symm⟩
            obtain ⟨t₀, ht0U, ht0not⟩ := Finset.exists_of_ssubset hssub
            have ht0z : t₀ ≠ z := fun h => ht0not (by simp [H4, h])
            have honly_x : ∀ u ∈ U, G.Adj x u ↔ u = v ∨ u = y ∨ u = z := by
              have heq : U.filter (G.Adj x) = {v, y, z} := by
                refine (eq_of_subset_of_card_le ?_ ?_).symm
                · intro u hu; simp only [mem_insert, mem_singleton] at hu
                  rcases hu with rfl | rfl | rfl
                  · exact mem_filter.mpr ⟨hv, hvx.symm⟩
                  · exact mem_filter.mpr ⟨hyU, haxy⟩
                  · exact mem_filter.mpr ⟨hzU, hxz⟩
                · rw [card_insert_of_notMem (by simp [(ne_of_mem_erase hy).symm, (ne_of_mem_erase hz).symm]),
                    card_pair hyz_ne]; unfold degU at hdx3; omega
              intro u hu
              have : u ∈ U.filter (G.Adj x) ↔ u ∈ ({v, y, z} : Finset (Fin n)) := by rw [heq]
              simpa [mem_filter, hu, mem_insert, mem_singleton] using this
            have honly_y : ∀ u ∈ U, G.Adj y u ↔ u = v ∨ u = x ∨ u = z := by
              have heq : U.filter (G.Adj y) = {v, x, z} := by
                refine (eq_of_subset_of_card_le ?_ ?_).symm
                · intro u hu; simp only [mem_insert, mem_singleton] at hu
                  rcases hu with rfl | rfl | rfl
                  · exact mem_filter.mpr ⟨hv, hvy.symm⟩
                  · exact mem_filter.mpr ⟨hxU, haxy.symm⟩
                  · exact mem_filter.mpr ⟨hzU, hyz⟩
                · rw [card_insert_of_notMem (by simp [(ne_of_mem_erase hx).symm, (ne_of_mem_erase hz).symm]),
                    card_pair hxz_ne]; unfold degU at hdy3; omega
              intro u hu
              have : u ∈ U.filter (G.Adj y) ↔ u ∈ ({v, x, z} : Finset (Fin n)) := by rw [heq]
              simpa [mem_filter, hu, mem_insert, mem_singleton] using this
            have hcut := not_isConnSet_of_sep (G := G) (U := U.erase z) (S := {v, x, y}) (x := v) (y := t₀)
              (mem_erase.mpr ⟨(ne_of_mem_erase hz).symm, hv⟩) (by simp)
              (mem_erase.mpr ⟨ht0z, ht0U⟩) (fun h => ht0not (by simp only [H4, mem_insert, mem_singleton] at h ⊢; tauto))
              (fun a ha b hb hbnot had => by
                obtain ⟨hbz, hbU⟩ := mem_erase.mp hb
                simp only [mem_insert, mem_singleton] at ha
                rcases ha with h1 | h1 | h1
                · rw [h1] at had
                  have hbv : b ≠ v := fun h => hbnot (by simp [h])
                  rcases (honly_v b (mem_erase.mpr ⟨hbv, hbU⟩)).mp had with rfl | rfl | rfl
                  · exact hbnot (by simp)
                  · exact hbnot (by simp)
                  · exact hbz rfl
                · rw [h1] at had
                  rcases (honly_x b hbU).mp had with rfl | rfl | rfl
                  · exact hbnot (by simp)
                  · exact hbnot (by simp)
                  · exact hbz rfl
                · rw [h1] at had
                  rcases (honly_y b hbU).mp had with rfl | rfl | rfl
                  · exact hbnot (by simp)
                  · exact hbnot (by simp)
                  · exact hbz rfl)
            exact hcut (h2conn z hzU)
          exact close_stalled3_k4 hno₀ hU_eq hxy hxz_ne (ne_of_mem_erase hx) hyz_ne (ne_of_mem_erase hy)
            (ne_of_mem_erase hz) haxy hxz hyz hvx hvy hvz hwvx₀ hwvy₀
        · by_cases hdz4 : degU G U z = 4
          · exact step3bii_discharge hno₀ h2conn hmin3 hv hx hy hz hxy hxz_ne hyz_ne haxy hxz hyz
              hvx hvy hvz honly_v hdx3 hdy3 hdz4 hwvx₀ hwvy₀
              (fun U' hlt hconn => ih_all G w₀ U' hlt hno₀ hconn)
          · exact step3bi_discharge hno₀ h2conn hmin3 hv hx hy hz hxy hxz_ne hyz_ne haxy hvx hvy hvz
              honly_v hdz4 ih_all
      rcases zmod3_cases c with rfl | rfl | rfl
      · exact (hcne rfl).elim
      · exact norm_one w hno hwvx hwvy
      · exact fiveState_neg (norm_one (fun e => -w e) (noZeroCycle_neg hno) (by rw [hwvx]; decide) (by rw [hwvy]; decide))
    · exact step3bi_discharge hno h2conn hmin3 hv hx hz hy hxz_ne hxy hyz_ne.symm hxz hvx hvz hvy
        (fun u hu => by rw [honly_v u hu]; tauto) (by omega) ih_all
  · exact step3bi_discharge hno h2conn hmin3 hv hy hz hx hyz_ne hxy.symm hxz_ne.symm hyz hvy hvz hvx
      (fun u hu => by rw [honly_v u hu]; tauto) (by omega) ih_all

-- Main 5-state induction theorem (strong induction on U.card, generalized over G and w)!
theorem fiveState_of_isConnSet :
    ∀ (k : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ZMod 3) (U : Finset (Fin n)),
      U.card = k → NoZeroCycle G w → IsConnSet G U → FiveState G w U (defM G U) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    intro G w U hcard hno hconn
    have ih_all : ∀ (G' : SimpleGraph (Fin n)) (w' : Sym2 (Fin n) → ZMod 3) (U' : Finset (Fin n)),
        U'.card < U.card → NoZeroCycle G' w' → IsConnSet G' U' → FiveState G' w' U' (defM G' U') :=
      fun G' w' U' hlt hno' hconn' => ihk U'.card (hcard ▸ hlt) G' w' U' rfl hno' hconn'
    have ih : ∀ (U' : Finset (Fin n)), U'.card < U.card → IsConnSet G U' → FiveState G w U' (defM G U') :=
      fun U' hlt hconn' => ih_all G w U' hlt hno hconn'
    -- Case 1: exists vertex of degree <= 1 in U -> leaf_peel_close (covers card = 1, 2 too!)
    by_cases hleaf : ∃ v ∈ U, degU G U v ≤ 1
    · obtain ⟨v, hv, hdv⟩ := hleaf
      exact leaf_peel_close hno hconn hv hdv ih
    push Not at hleaf
    have hmin2 : ∀ u ∈ U, 2 ≤ degU G U u := fun u hu => hleaf u hu
    -- Note U.card >= 3 since U is nonempty and every vertex has >= 2 neighbors in U \ {u}
    have hcard3 : 3 ≤ U.card := by
      obtain ⟨u, hu⟩ := hconn.1
      have h2 := hmin2 u hu
      have hsub : U.filter (G.Adj u) ⊆ U.erase u := fun t ht => by
        obtain ⟨htU, had⟩ := mem_filter.mp ht
        exact mem_erase.mpr ⟨had.ne.symm, htU⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem hu] at hle
      unfold degU at h2; omega
    -- Case 2: U.card = 3 -> triangle, every vertex has degU = 2 -> triad_lemma -> ConfigC2!
    by_cases hc3 : U.card = 3
    · obtain ⟨a, ha⟩ := hconn.1
      have h2a := hmin2 a ha
      have hda_eq : U.filter (G.Adj a) = U.erase a := by
        refine eq_of_subset_of_card_le (fun t ht => mem_erase.mpr ⟨(mem_filter.mp ht).2.ne.symm, (mem_filter.mp ht).1⟩) ?_
        rw [card_erase_of_mem ha, hc3]; unfold degU at h2a; omega
      have hcard_er : (U.erase a).card = 2 := by rw [card_erase_of_mem ha, hc3]
      obtain ⟨b, c, hbc, hpair⟩ := Finset.card_eq_two.mp hcard_er
      have hb_er : b ∈ U.erase a := by rw [hpair]; simp
      have hc_er : c ∈ U.erase a := by rw [hpair]; simp
      have hbU : b ∈ U := mem_of_mem_erase hb_er
      have hcU : c ∈ U := mem_of_mem_erase hc_er
      have hab_ne : a ≠ b := (ne_of_mem_erase hb_er).symm
      have hac_ne : a ≠ c := (ne_of_mem_erase hc_er).symm
      have hab : G.Adj a b := (mem_filter.mp (hda_eq.symm ▸ hb_er)).2
      have hac : G.Adj a c := (mem_filter.mp (hda_eq.symm ▸ hc_er)).2
      have h2b := hmin2 b hbU
      have hdb_eq : U.filter (G.Adj b) = U.erase b := by
        refine eq_of_subset_of_card_le (fun t ht => mem_erase.mpr ⟨(mem_filter.mp ht).2.ne.symm, (mem_filter.mp ht).1⟩) ?_
        rw [card_erase_of_mem hbU, hc3]; unfold degU at h2b; omega
      have hbc_adj : G.Adj b c := (mem_filter.mp (hdb_eq.symm ▸ mem_erase.mpr ⟨hbc.symm, hcU⟩)).2
      have hdeg_le2 : ∀ u ∈ U, degU G U u ≤ 2 := fun u hu => by
        have hsub : U.filter (G.Adj u) ⊆ U.erase u := fun t ht =>
          mem_erase.mpr ⟨(mem_filter.mp ht).2.ne.symm, (mem_filter.mp ht).1⟩
        unfold degU; have := card_le_card hsub; rw [card_erase_of_mem hu, hc3] at this; omega
      have hma : 2 ≤ defM G U a := by unfold defM; have := hdeg_le2 a ha; omega
      have hmb : 2 ≤ defM G U b := by unfold defM; have := hdeg_le2 b hbU; omega
      have hmc : 2 ≤ defM G U c := by unfold defM; have := hdeg_le2 c hcU; omega
      left; right; right; left
      refine triad_lemma hno ha hbU hcU hab_ne hbc hac_ne.symm hma hmb hmc
        (Walk.cons hab .nil) (Walk.cons hbc_adj .nil) (Walk.cons hac.symm .nil)
        (by simp [hab.ne]) (by simp [hbc_adj.ne]) (by simp [hac.ne.symm])
        (inSet_cons ha (inSet_nil hbU)) (inSet_cons hbU (inSet_nil hcU)) (inSet_cons hcU (inSet_nil ha))
        ?_ ?_ ?_
      · intro z hz1 hz2; simp at hz1 hz2; rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2 <;> simp_all
      · intro z hz1 hz2; simp at hz1 hz2; rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2 <;> simp_all
      · intro z hz1 hz2; simp at hz1 hz2; rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2 <;> simp_all
    have hcard4 : 4 ≤ U.card := by omega
    -- Case 3: not 2-connected -> cut_split_close!
    by_cases h2conn : IsTwoConn G U
    · -- Case 4: exists vertex of degree 2 in U -> deg2_triangle_discharge / deg2_nonadj_discharge!
      by_cases hdeg2 : ∃ u₂ ∈ U, degU G U u₂ = 2
      · obtain ⟨u₂, hu2, hdu2⟩ := hdeg2
        obtain ⟨p, q, hpq, hpair⟩ := Finset.card_eq_two.mp hdu2
        obtain ⟨hpU, hup⟩ := mem_filter.mp (hpair ▸ mem_insert_self p {q})
        obtain ⟨hqU, huq⟩ := mem_filter.mp (hpair ▸ mem_insert_of_mem (mem_singleton_self q))
        have hp : p ∈ U.erase u₂ := mem_erase.mpr ⟨hup.ne.symm, hpU⟩
        have hq : q ∈ U.erase u₂ := mem_erase.mpr ⟨huq.ne.symm, hqU⟩
        have honly : ∀ z ∈ U.erase u₂, G.Adj u₂ z ↔ z = p ∨ z = q := fun z hz => by
          have : z ∈ U.filter (G.Adj u₂) ↔ z ∈ ({p, q} : Finset (Fin n)) := by rw [hpair]
          simpa [mem_filter, mem_of_mem_erase hz, mem_insert, mem_singleton] using this
        by_cases hadj : G.Adj p q
        · exact deg2_triangle_discharge hno h2conn hmin2 hcard4 hu2 hp hq hpq hadj hup huq honly ih
        · exact deg2_nonadj_discharge hno h2conn hmin2 hu2 hp hq hpq hadj hup huq honly ih_all
      · -- Case 5: min-degree >= 3 AND 2-connected! Pick v maximizing defM G U v!
        push Not at hdeg2
        have hmin3 : ∀ u ∈ U, 3 ≤ degU G U u := fun u hu => by
          have h2 := hmin2 u hu; have hne := hdeg2 u hu; omega
        obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image U (defM G U) hconn.1
        let C := U.erase v
        have hClt : C.card < U.card := card_erase_lt_of_mem hv
        have hCconn : IsConnSet G C := h2conn v hv
        have hmin2C : ∀ u ∈ C, 2 ≤ degU G C u := fun u hu => by
          have hd : degU G U u = degU G C u + if G.Adj v u then 1 else 0 := degU_erase_eq (G := G) hv hu
          have h3 := hmin3 u (mem_of_mem_erase hu)
          split_ifs at hd <;> omega
        rcases ih C hClt hCconn with
            (hAc | hBc | hC2c | hC3c) | ⟨c, ck, Vcore, f, tail, hcore, hnd, hdis, hCV, hedg⟩
        · exfalso; obtain ⟨u, hu, h4⟩ := hAc; have := hmin2C u hu; unfold defM at h4; omega
        · exfalso; obtain ⟨u, hu, _, _, _, h3, _⟩ := hBc; have := hmin2C u hu; unfold defM at h3; omega
        · rcases lift_configC2_max hno hv hmax hC2c with hcl | hst
          · exact Or.inl hcl
          · exact stalled_deg3_discharge hno h2conn hmin3 hv hmax hst ih_all
        · exact Or.inl (Or.inr (Or.inr (Or.inr (lift_configC3_max hno hv hmax hC3c))))
        · cases tail with
          | nil =>
            have hCV' : C = Vcore := by simpa using hCV
            have hex : ∃ u ∈ Vcore, G.Adj v u := by
              have hpos : 0 < (U.filter (G.Adj v)).card := by have := hmin3 v hv; unfold degU at this; omega
              obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
              obtain ⟨huU, hvu⟩ := mem_filter.mp hu
              exact ⟨u, hCV' ▸ mem_erase.mpr ⟨hvu.ne.symm, huU⟩, hvu⟩
            exact close_L0_sin hno hcore hv hCV' hmax hex
          | cons t1 rest =>
            exfalso
            obtain ⟨pre, pL, htail⟩ := list_split_last (t1 :: rest) (List.cons_ne_nil _ _)
            rw [htail] at hnd hdis hCV hedg
            have hpL_C : pL ∈ C := hCV ▸ mem_union_right _ (List.mem_toFinset.mpr (by simp))
            have hd1 := corePendant_degU_last hcore hnd hdis hCV hedg
            have hd2 := hmin2C pL hpL_C
            omega
    · exact Or.inl (cut_split_close hno hconn hcard3 hmin2 h2conn ih)

end Step3bAndMain

end OMA.P_arxiv_2407_01198_R1_H2_R2_H1

theorem OMA.solution : OMA.R_arxiv_2407_01198_R1_H2_R2.H1 := by
  intro A _ _ n G _ wv we hconn hcard3 hmin4 _ _ _ _ _ _ _ _ _
  obtain ⟨φ⟩ := OMA.P_arxiv_2407_01198_R1_H2_R2_H1.exists_addEquiv_zmod3 A hcard3
  let w := OMA.P_arxiv_2407_01198_R1_H2_R2_H1.absorbWeight φ wv we
  by_contra hnone
  push Not at hnone
  have hno : OMA.P_arxiv_2407_01198_R1_H2_R2_H1.NoZeroCycle G w := by
    intro u p hcyc h0
    have hφ : φ (OMA.S_arxiv_2407_01198.cycleWeight G wv we p) = 0 := by
      rw [← OMA.P_arxiv_2407_01198_R1_H2_R2_H1.walkWeight_absorb_closed φ wv we p]
      exact h0
    exact hnone u p hcyc (φ.map_eq_zero_iff.mp hφ)
  have hconn_univ : OMA.P_arxiv_2407_01198_R1_H2_R2_H1.IsConnSet G Finset.univ := by
    refine ⟨Finset.univ_nonempty_iff.mpr hconn.nonempty, fun x _ y _ => ?_⟩
    obtain ⟨p⟩ := hconn x y
    exact ⟨p.toPath.1, p.toPath.2, fun _ _ => Finset.mem_univ _⟩
  have hdeg4 : ∀ u ∈ (Finset.univ : Finset (Fin n)),
      4 ≤ OMA.P_arxiv_2407_01198_R1_H2_R2_H1.degU G Finset.univ u := by
    intro u _
    have hmin_le : G.minDegree ≤ G.degree u := G.minDegree_le_degree u
    have hdeg_eq : OMA.P_arxiv_2407_01198_R1_H2_R2_H1.degU G Finset.univ u = G.degree u := by
      unfold OMA.P_arxiv_2407_01198_R1_H2_R2_H1.degU
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext z; simp [SimpleGraph.mem_neighborFinset]
    omega
  have hm0 : ∀ u ∈ (Finset.univ : Finset (Fin n)),
      OMA.P_arxiv_2407_01198_R1_H2_R2_H1.defM G Finset.univ u = 0 := fun u hu => by
    unfold OMA.P_arxiv_2407_01198_R1_H2_R2_H1.defM
    have := hdeg4 u hu; omega
  rcases OMA.P_arxiv_2407_01198_R1_H2_R2_H1.fiveState_of_isConnSet
      (Finset.univ : Finset (Fin n)).card G w Finset.univ rfl hno hconn_univ with
      (hA | hB | hC2 | hC3) | hcp
  · obtain ⟨u, hu, h4⟩ := hA; rw [hm0 u hu] at h4; omega
  · obtain ⟨u, hu, _, _, _, h3, _⟩ := hB; rw [hm0 u hu] at h3; omega
  · obtain ⟨u, hu, _, _, _, h2, _, _⟩ := hC2; rw [hm0 u hu] at h2; omega
  · obtain ⟨u, hu, _, _, _, h1, _, _⟩ := hC3; rw [hm0 u hu] at h1; omega
  · exact OMA.P_arxiv_2407_01198_R1_H2_R2_H1.corePendant_not_minDeg4 hcp hdeg4

