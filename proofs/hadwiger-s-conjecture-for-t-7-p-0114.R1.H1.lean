import OMAReductions.R_hadwiger_s_conjecture_for_t_7_p_0114_R1

namespace OMA.P_hadwiger_s_conjecture_for_t_7_p_0114_R1_H1

open SimpleGraph
open scoped Classical

-- ============================================================================
-- Section 1: Kempe Chains, Gluing Criterion, and Extremal Boundary Coloring
-- ============================================================================

-- Two-color subgraph on a vertex subset X
private def twoColorGraph {V : Type} (G : SimpleGraph V) (X : Set V)
    {C : Type} (c : V → C) (a b : C) : SimpleGraph {x : V // x ∈ X ∧ (c x = a ∨ c x = b)} :=
  G.induce {x : V | x ∈ X ∧ (c x = a ∨ c x = b)}

-- Kempe reachability inside X using only colors a and b
private def KempeReach {V : Type} (G : SimpleGraph V) (X : Set V)
    {C : Type} (c : V → C) (a b : C) (u v : V) : Prop :=
  ∃ (hu : u ∈ X ∧ (c u = a ∨ c u = b)) (hv : v ∈ X ∧ (c v = a ∨ c v = b)),
    (twoColorGraph G X c a b).Reachable ⟨u, hu⟩ ⟨v, hv⟩

private lemma kempeReach_refl {V : Type} {G : SimpleGraph V} {X : Set V}
    {C : Type} {c : V → C} {a b : C} {u : V} (hu : u ∈ X) (hc : c u = a ∨ c u = b) :
    KempeReach G X c a b u u :=
  ⟨⟨hu, hc⟩, ⟨hu, hc⟩, Reachable.refl _⟩

private lemma kempeReach_symm {V : Type} {G : SimpleGraph V} {X : Set V}
    {C : Type} {c : V → C} {a b : C} {u v : V} (h : KempeReach G X c a b u v) :
    KempeReach G X c a b v u := by
  obtain ⟨hu, hv, hr⟩ := h
  exact ⟨hv, hu, hr.symm⟩

private lemma kempeReach_trans {V : Type} {G : SimpleGraph V} {X : Set V}
    {C : Type} {c : V → C} {a b : C} {u v w : V}
    (h1 : KempeReach G X c a b u v) (h2 : KempeReach G X c a b v w) :
    KempeReach G X c a b u w := by
  obtain ⟨hu, hv, hr1⟩ := h1
  obtain ⟨_, hw, hr2⟩ := h2
  exact ⟨hu, hw, hr1.trans hr2⟩

private lemma kempeReach_comm {V : Type} {G : SimpleGraph V} {X : Set V}
    {C : Type} {c : V → C} {a b : C} {u v : V} (h : KempeReach G X c a b u v) :
    KempeReach G X c b a u v := by
  obtain ⟨⟨huX, huc⟩, ⟨hvX, hvc⟩, ⟨p⟩⟩ := h
  let f : twoColorGraph G X c a b →g twoColorGraph G X c b a :=
    ⟨fun x => ⟨x.1, x.2.1, x.2.2.symm⟩, fun {_ _} e => e⟩
  exact ⟨⟨huX, huc.symm⟩, ⟨hvX, hvc.symm⟩, ⟨p.map f⟩⟩

private lemma kempeReach_adj {V : Type} {G : SimpleGraph V} {X : Set V}
    {C : Type} {c : V → C} {a b : C} {u v : V}
    (hu : u ∈ X) (hv : v ∈ X) (hcu : c u = a ∨ c u = b) (hcv : c v = a ∨ c v = b)
    (hadj : G.Adj u v) : KempeReach G X c a b u v :=
  ⟨⟨hu, hcu⟩, ⟨hv, hcv⟩, Adj.reachable (induce_adj.mpr hadj)⟩

-- The (a, b)-component of a vertex u inside X
private def kempeComp {V : Type} (G : SimpleGraph V) (X : Set V)
    {C : Type} (c : V → C) (a b : C) (u : V) : Set V :=
  {v : V | KempeReach G X c a b u v}

private lemma mem_kempeComp_self {V : Type} {G : SimpleGraph V} {X : Set V}
    {C : Type} {c : V → C} {a b : C} {u : V} (hu : u ∈ X) (hc : c u = a ∨ c u = b) :
    u ∈ kempeComp G X c a b u :=
  kempeReach_refl hu hc

private lemma kempeComp_subset {V : Type} {G : SimpleGraph V} {X : Set V}
    {C : Type} {c : V → C} {a b : C} {u : V} :
    kempeComp G X c a b u ⊆ X := fun _ ⟨_, hv, _⟩ => hv.1

private lemma kempeComp_color {V : Type} {G : SimpleGraph V} {X : Set V}
    {C : Type} {c : V → C} {a b : C} {u v : V} (hv : v ∈ kempeComp G X c a b u) :
    c v = a ∨ c v = b := hv.2.choose.2

private lemma kempeComp_connected {V : Type} {G : SimpleGraph V} {X : Set V}
    {C : Type} {c : V → C} {a b : C} {u : V} (hu : u ∈ X) (hc : c u = a ∨ c u = b) :
    (G.induce (kempeComp G X c a b u)).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u, mem_kempeComp_self hu hc⟩, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨hu', hv', ⟨p⟩⟩ := hv
  have hwalk : ∀ {x y : {z : V // z ∈ X ∧ (c z = a ∨ c z = b)}}
      (q : (twoColorGraph G X c a b).Walk x y)
      (hx : KempeReach G X c a b u x.1),
      (G.induce (kempeComp G X c a b u)).Reachable
        ⟨x.1, hx⟩ ⟨y.1, kempeReach_trans hx ⟨x.2, y.2, ⟨q⟩⟩⟩ := by
    intro x y q
    induction q with
    | nil => intro _; exact Reachable.refl _
    | @cons x z y e q ih =>
      intro hx
      have hz : KempeReach G X c a b u z.1 :=
        kempeReach_trans hx ⟨x.2, z.2, Adj.reachable e⟩
      have hadj : (G.induce (kempeComp G X c a b u)).Adj ⟨x.1, hx⟩ ⟨z.1, hz⟩ := e
      exact hadj.reachable.trans (ih hz)
  exact hwalk p (kempeReach_refl hu hc)

private lemma kempeComp_closed_adj {V : Type} {G : SimpleGraph V} {X : Set V}
    {C : Type} {c : V → C} {a b : C} {u x y : V}
    (hx : x ∈ kempeComp G X c a b u) (hyX : y ∈ X) (hadj : G.Adj x y)
    (hyc : c y = a ∨ c y = b) : y ∈ kempeComp G X c a b u :=
  kempeReach_trans hx (kempeReach_adj (kempeComp_subset hx) hyX (kempeComp_color hx) hyc hadj)

-- Swapping two colors on a Kempe component preserves proper coloring on X!
private def swapColor {C : Type} [DecidableEq C] (a b x : C) : C :=
  if x = a then b else if x = b then a else x

private lemma swapColor_self_left {C : Type} [DecidableEq C] (a b : C) :
    swapColor a b a = b := by simp [swapColor]

private lemma swapColor_self_right {C : Type} [DecidableEq C] (a b : C) :
    swapColor a b b = a := by
  by_cases h : b = a <;> simp [swapColor, h]

private lemma swapColor_other {C : Type} [DecidableEq C] {a b x : C} (ha : x ≠ a) (hb : x ≠ b) :
    swapColor a b x = x := by simp [swapColor, ha, hb]

private lemma swapColor_injective {C : Type} [DecidableEq C] (a b : C) :
    Function.Injective (swapColor a b) := by
  intro x y h
  by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h3 : y = a <;> by_cases h4 : y = b <;>
    simp_all [swapColor]

private lemma swapColor_mem_pair {C : Type} [DecidableEq C] {a b x : C}
    (hx : x = a ∨ x = b) : swapColor a b x = a ∨ swapColor a b x = b := by
  rcases hx with hxa | hxb
  · rw [hxa]; right; exact swapColor_self_left a b
  · rw [hxb]; left; exact swapColor_self_right a b

private lemma swap_on_kempeComp_proper {V : Type} {G : SimpleGraph V} {X : Set V}
    {C : Type} [DecidableEq C] {c : V → C}
    (hprop : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → c x ≠ c y)
    (a b : C) (u : V) :
    let K := kempeComp G X c a b u
    let c' := fun v => if v ∈ K then swapColor a b (c v) else c v
    ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → c' x ≠ c' y := by
  intro K c' x hx y hy hadj
  dsimp only [c']
  by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
  · simp only [if_pos hxK, if_pos hyK]
    exact fun h => hprop x hx y hy hadj (swapColor_injective a b h)
  · simp only [if_pos hxK, if_neg hyK]
    have hcx := swapColor_mem_pair (kempeComp_color hxK)
    intro heq
    have hcy : c y = a ∨ c y = b := by rw [← heq]; exact hcx
    exact hyK (kempeComp_closed_adj hxK hy hadj hcy)
  · simp only [if_neg hxK, if_pos hyK]
    have hcy := swapColor_mem_pair (kempeComp_color hyK)
    intro heq
    have hcx : c x = a ∨ c x = b := by rw [heq]; exact hcy
    exact hxK (kempeComp_closed_adj hyK hx hadj.symm hcx)
  · simp only [if_neg hxK, if_neg hyK]
    exact hprop x hx y hy hadj

-- Component of G.induce Y containing u
private def compIn {V : Type} (G : SimpleGraph V) (Y : Set V) (u : V) : Set V :=
  {v : V | ∃ (hu : u ∈ Y) (hv : v ∈ Y), (G.induce Y).Reachable ⟨u, hu⟩ ⟨v, hv⟩}

private lemma mem_compIn_self {V : Type} {G : SimpleGraph V} {Y : Set V} {u : V} (hu : u ∈ Y) :
    u ∈ compIn G Y u :=
  ⟨hu, hu, Reachable.refl _⟩

private lemma compIn_subset {V : Type} {G : SimpleGraph V} {Y : Set V} {u : V} :
    compIn G Y u ⊆ Y := fun _ ⟨_, hv, _⟩ => hv

private lemma compIn_connected {V : Type} {G : SimpleGraph V} {Y : Set V} {u : V} (hu : u ∈ Y) :
    (G.induce (compIn G Y u)).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u, mem_compIn_self hu⟩, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨_, hvY, ⟨p⟩⟩ := hv
  have hwalk : ∀ {x y : Y} (q : (G.induce Y).Walk x y) (hx : x.1 ∈ compIn G Y u),
      (G.induce (compIn G Y u)).Reachable ⟨x.1, hx⟩
        ⟨y.1, ⟨hu, y.2, hx.2.choose_spec.trans ⟨q⟩⟩⟩ := by
    intro x y q
    induction q with
    | nil => intro _; exact Reachable.refl _
    | @cons x z y e q ih =>
      intro hx
      have hz : z.1 ∈ compIn G Y u := ⟨hu, z.2, hx.2.choose_spec.trans (Adj.reachable e)⟩
      have hadj : (G.induce (compIn G Y u)).Adj ⟨x.1, hx⟩ ⟨z.1, hz⟩ := e
      exact hadj.reachable.trans (ih hz)
  exact hwalk p (mem_compIn_self hu)

private lemma compIn_closed_adj {V : Type} {G : SimpleGraph V} {Y : Set V} {u x y : V}
    (hx : x ∈ compIn G Y u) (hy : y ∈ Y) (hadj : G.Adj x y) : y ∈ compIn G Y u := by
  obtain ⟨hu, hxY, hr⟩ := hx
  exact ⟨hu, hy, hr.trans (Adj.reachable (induce_adj.mpr hadj))⟩

private lemma compIn_eq_or_disjoint {V : Type} {G : SimpleGraph V} {Y : Set V} {u v : V} :
    compIn G Y u = compIn G Y v ∨ Disjoint (compIn G Y u) (compIn G Y v) := by
  by_cases h : ∃ w, w ∈ compIn G Y u ∧ w ∈ compIn G Y v
  · left
    obtain ⟨w, ⟨hu, hwY, hru⟩, ⟨hv, _, hrv⟩⟩ := h
    ext z
    constructor
    · rintro ⟨_, hzY, hrz⟩
      exact ⟨hv, hzY, hrv.trans (hru.symm.trans hrz)⟩
    · rintro ⟨_, hzY, hrz⟩
      exact ⟨hu, hzY, hru.trans (hrv.symm.trans hrz)⟩
  · right
    push Not at h
    exact Set.disjoint_left.mpr fun w hw => h w hw

-- ============================================================================
-- Unified Gluing Criterion
-- ============================================================================

private structure Separation {V : Type} (G : SimpleGraph V) (S A B : Set V) : Prop where
  hA_ne : A.Nonempty
  hB_ne : B.Nonempty
  hdisj_AS : Disjoint A S
  hdisj_BS : Disjoint B S
  hdisj_AB : Disjoint A B
  hcover : A ∪ B ∪ S = Set.univ
  hno_edge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

private lemma separation_symm {V : Type} {G : SimpleGraph V} {S A B : Set V}
    (h : Separation G S A B) : Separation G S B A where
  hA_ne := h.hB_ne
  hB_ne := h.hA_ne
  hdisj_AS := h.hdisj_BS
  hdisj_BS := h.hdisj_AS
  hdisj_AB := h.hdisj_AB.symm
  hcover := by rw [Set.union_comm B A]; exact h.hcover
  hno_edge := fun b hb a ha hadj => h.hno_edge a ha b hb hadj.symm

-- Unified 6-faithful gluing lemma: a 6-faithful model on A ∪ S of size ≤ |S| colors G!
private lemma gluing_of_faithful {V : Type} [Fintype V] {G : SimpleGraph V}
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V →
      ∀ B : W → Set V, (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i, (G.induce (B i)).Connected) →
      (∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) →
      H.Colorable 6)
    {S A B : Set V} (hsep : Separation G S A B)
    {ι : Type} [Fintype ι] (M : ι → Set V)
    (hcard : Fintype.card ι ≤ S.ncard)
    (hsub : ∀ i, M i ⊆ A ∪ S)
    (hdisj : ∀ i j, i ≠ j → Disjoint (M i) (M j))
    (hconn : ∀ i, (G.induce (M i)).Connected)
    (hcoverS : ∀ s ∈ S, ∃ i, s ∈ M i)
    (hfaithful : ∀ γ : ι → Fin 6,
      (∀ i j, i ≠ j → (∃ x ∈ M i, ∃ y ∈ M j, G.Adj x y) → γ i ≠ γ j) →
      ∃ ψ : V → Fin 6,
        (∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → ψ x ≠ ψ y) ∧
        (∀ i, ∀ s ∈ S, s ∈ M i → ψ s = γ i)) :
    G.Colorable 6 := by
  -- Build minor on W = {b : V // b ∈ B} ⊕ ι
  let W := {b : V // b ∈ B} ⊕ ι
  let br : W → Set V := fun w => match w with
    | .inl b => {b.1}
    | .inr i => M i
  let H : SimpleGraph W :=
    { Adj := fun u v => u ≠ v ∧ ∃ x ∈ br u, ∃ y ∈ br v, G.Adj x y
      symm := ⟨fun u v h => ⟨h.1.symm, let ⟨x, hx, y, hy, e⟩ := h.2; ⟨y, hy, x, hx, e.symm⟩⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  have hlt : Fintype.card W < Fintype.card V := by
    have hW : Fintype.card W = B.ncard + Fintype.card ι := by
      dsimp only [W]
      rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hBS : (B ∪ S).ncard = B.ncard + S.ncard := Set.ncard_union_eq hsep.hdisj_BS
    have hV : Fintype.card V = (A ∪ (B ∪ S)).ncard := by
      have hu : A ∪ (B ∪ S) = Set.univ := by rw [← Set.union_assoc]; exact hsep.hcover
      rw [hu, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hdisj_A : Disjoint A (B ∪ S) := Set.disjoint_union_right.mpr ⟨hsep.hdisj_AB, hsep.hdisj_AS⟩
    have hABS : (A ∪ (B ∪ S)).ncard = A.ncard + (B ∪ S).ncard := Set.ncard_union_eq hdisj_A
    have hApos : 0 < A.ncard := (Set.ncard_pos).mpr hsep.hA_ne
    omega
  have hbr_disj : ∀ u v : W, u ≠ v → Disjoint (br u) (br v) := by
    intro u v huv
    cases u with
    | inl b1 =>
      cases v with
      | inl b2 =>
        have hne : b1.1 ≠ b2.1 := fun h => huv (congrArg Sum.inl (Subtype.ext h))
        exact Set.disjoint_singleton.mpr hne
      | inr i =>
        refine Set.disjoint_singleton_left.mpr fun hmem => ?_
        rcases hsub i hmem with hA | hS
        · exact Set.disjoint_left.mp hsep.hdisj_AB hA b1.2
        · exact Set.disjoint_left.mp hsep.hdisj_BS b1.2 hS
    | inr i =>
      cases v with
      | inl b2 =>
        refine Set.disjoint_singleton_right.mpr fun hmem => ?_
        rcases hsub i hmem with hA | hS
        · exact Set.disjoint_left.mp hsep.hdisj_AB hA b2.2
        · exact Set.disjoint_left.mp hsep.hdisj_BS b2.2 hS
      | inr j =>
        exact hdisj i j (fun h => huv (congrArg Sum.inr h))
  have hbr_conn : ∀ u : W, (G.induce (br u)).Connected := by
    intro u; cases u with
    | inl b => exact OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.singleton_conn G b.1
    | inr i => exact hconn i
  obtain ⟨C⟩ := small W H hlt br hbr_disj hbr_conn (fun {_ _} e => e.2)
  let γ : ι → Fin 6 := fun i => C (.inr i)
  have hγ_prop : ∀ i j, i ≠ j → (∃ x ∈ M i, ∃ y ∈ M j, G.Adj x y) → γ i ≠ γ j := by
    intro i j hij hadj
    exact C.valid ⟨fun h => hij (Sum.inr.inj h), hadj⟩
  obtain ⟨ψ, hψ_prop, hψ_agree⟩ := hfaithful γ hγ_prop
  refine ⟨Coloring.mk (fun v => if hv : v ∈ B then C (.inl ⟨v, hv⟩) else ψ v) ?_⟩
  intro x y hadj
  have hx_mem : x ∈ B ∨ x ∈ A ∪ S := by
    have h : x ∈ A ∪ B ∪ S := hsep.hcover.symm ▸ Set.mem_univ x
    rcases h with (hA | hB) | hS
    · exact Or.inr (Or.inl hA)
    · exact Or.inl hB
    · exact Or.inr (Or.inr hS)
  have hy_mem : y ∈ B ∨ y ∈ A ∪ S := by
    have h : y ∈ A ∪ B ∪ S := hsep.hcover.symm ▸ Set.mem_univ y
    rcases h with (hA | hB) | hS
    · exact Or.inr (Or.inl hA)
    · exact Or.inl hB
    · exact Or.inr (Or.inr hS)
  by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
  · simp only [dif_pos hxB, dif_pos hyB]
    exact C.valid ⟨fun h => hadj.ne (congrArg Subtype.val (Sum.inl.inj h)), x, rfl, y, rfl, hadj⟩
  · simp only [dif_pos hxB, dif_neg hyB]
    have hyAS : y ∈ A ∪ S := hy_mem.resolve_left hyB
    have hyS : y ∈ S := hyAS.resolve_left (fun hyA => hsep.hno_edge y hyA x hxB hadj.symm)
    obtain ⟨i, hi⟩ := hcoverS y hyS
    rw [hψ_agree i y hyS hi]
    exact C.valid ⟨by simp, x, rfl, y, hi, hadj⟩
  · simp only [dif_neg hxB, dif_pos hyB]
    have hxAS : x ∈ A ∪ S := hx_mem.resolve_left hxB
    have hxS : x ∈ S := hxAS.resolve_left (fun hxA => hsep.hno_edge x hxA y hyB hadj)
    obtain ⟨i, hi⟩ := hcoverS x hxS
    rw [hψ_agree i x hxS hi]
    exact C.valid ⟨by simp, x, hi, y, rfl, hadj⟩
  · simp only [dif_neg hxB, dif_neg hyB]
    exact hψ_prop x (hx_mem.resolve_left hxB) y (hy_mem.resolve_left hyB) hadj

-- Helper: permuting Fin 6 colors preserves properness
private lemma perm_proper {V : Type} {G : SimpleGraph V} {X : Set V}
    {φ : V → Fin 6} (hprop : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → φ x ≠ φ y)
    (σ : Equiv.Perm (Fin 6)) :
    ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → σ (φ x) ≠ σ (φ y) :=
  fun x hx y hy hadj h => hprop x hx y hy hadj (σ.injective h)

-- Helper: extending an injective partial map on a subset of Fin 6 to a Perm (Fin 6)
private lemma exists_perm_of_injOn {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : α → α) (hinj : Set.InjOn f ↑s) :
    ∃ σ : Equiv.Perm α, ∀ x ∈ s, σ x = f x := by
  have hcard_eq : (Finset.univ \ s).card = (Finset.univ \ s.image f).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.inter_univ,
      Finset.card_image_of_injOn hinj]
  have hcard_sub : Fintype.card {x : α // x ∉ s} = Fintype.card {y : α // y ∉ s.image f} := by
    have h1 : Fintype.card {x : α // x ∉ s} = (Finset.univ \ s).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
        fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩, fun _ => rfl, fun _ => rfl⟩
    have h2 : Fintype.card {y : α // y ∉ s.image f} = (Finset.univ \ s.image f).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun y => ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, y.2⟩⟩,
        fun y => ⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [h1, h2, hcard_eq]
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard_sub
  let g : α → α := fun x => if hx : x ∈ s then f x else (e ⟨x, hx⟩).1
  have hginj : Function.Injective g := by
    intro x y hxy
    dsimp only [g] at hxy
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · simp only [dif_pos hx, dif_pos hy] at hxy
      exact hinj hx hy hxy
    · simp only [dif_pos hx, dif_neg hy] at hxy
      exact ((e ⟨y, hy⟩).2 (hxy ▸ Finset.mem_image_of_mem f hx)).elim
    · simp only [dif_neg hx, dif_pos hy] at hxy
      exact ((e ⟨x, hx⟩).2 (hxy.symm ▸ Finset.mem_image_of_mem f hy)).elim
    · simp only [dif_neg hx, dif_neg hy] at hxy
      exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), fun x hx => ?_⟩
  simp [g, hx]

-- Contracting U ∪ C0 (where C0 is connected and touches all of U) yields a U-monochromatic 6-coloring of G[A ∪ S]
private lemma exists_U_mono_coloring {V : Type} [Fintype V] {G : SimpleGraph V}
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V →
      ∀ B : W → Set V, (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i, (G.induce (B i)).Connected) →
      (∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) →
      H.Colorable 6)
    {S A B B0 U : Set V} (hsep : Separation G S A B)
    (hB0_sub : B0 ⊆ B) (hB0_conn : (G.induce B0).Connected)
    (hU_sub : U ⊆ S) (hU_ge2 : 2 ≤ U.ncard)
    (hU_ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y)
    (hB0_adj : ∀ u ∈ U, ∃ b ∈ B0, G.Adj u b) :
    ∃ φ : V → Fin 6, (∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ x ≠ φ y) ∧
      ∃ cU : Fin 6, ∀ u ∈ U, φ u = cU := by
  let W := Option {x : V // x ∈ A ∪ (S \ U)}
  let br : W → Set V := fun w => match w with
    | none => U ∪ B0
    | some x => {x.1}
  let H : SimpleGraph W :=
    { Adj := fun u v => u ≠ v ∧ ∃ x ∈ br u, ∃ y ∈ br v, G.Adj x y
      symm := ⟨fun u v h => ⟨h.1.symm, let ⟨x, hx, y, hy, e⟩ := h.2; ⟨y, hy, x, hx, e.symm⟩⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  have hdisj_U_AS : Disjoint (U ∪ B0) (A ∪ (S \ U)) := by
    refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
    · refine Set.disjoint_union_right.mpr ⟨?_, Set.disjoint_sdiff_right⟩
      exact hsep.hdisj_AS.symm.mono_left hU_sub
    · refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
      · exact hsep.hdisj_AB.symm.mono_left hB0_sub
      · exact hsep.hdisj_BS.mono hB0_sub Set.sdiff_subset
  have hlt : Fintype.card W < Fintype.card V := by
    have hW : Fintype.card W = (A ∪ (S \ U)).ncard + 1 := by
      dsimp only [W]
      rw [Fintype.card_option, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hU_B0 : Disjoint U B0 := hsep.hdisj_BS.symm.mono hU_sub hB0_sub
    have hB0_pos : 0 < B0.ncard := by
      obtain ⟨⟨b0, hb0⟩⟩ := hB0_conn.nonempty
      exact (Set.ncard_pos).mpr ⟨b0, hb0⟩
    have hsubV : (U ∪ B0) ∪ (A ∪ (S \ U)) ⊆ Set.univ := Set.subset_univ _
    have hle := Set.ncard_le_ncard hsubV
    rw [Set.ncard_union_eq hdisj_U_AS, Set.ncard_union_eq hU_B0, Set.ncard_univ,
      Nat.card_eq_fintype_card] at hle
    omega
  have hbr_disj : ∀ u v : W, u ≠ v → Disjoint (br u) (br v) := by
    intro u v huv
    cases u with
    | none =>
      cases v with
      | none => exact (huv rfl).elim
      | some x => exact Set.disjoint_singleton_right.mpr fun hm =>
          Set.disjoint_left.mp hdisj_U_AS hm x.2
    | some x =>
      cases v with
      | none => exact Set.disjoint_singleton_left.mpr fun hm =>
          Set.disjoint_left.mp hdisj_U_AS hm x.2
      | some y => exact Set.disjoint_singleton.mpr fun h => huv (congrArg some (Subtype.ext h))
  have hbr_conn : ∀ w : W, (G.induce (br w)).Connected := by
    intro w; cases w with
    | none =>
      obtain ⟨⟨b0, hb0⟩⟩ := hB0_conn.nonempty
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨b0, Or.inr hb0⟩, ?_⟩
      let inc : G.induce B0 →g G.induce (U ∪ B0) :=
        ⟨fun x => ⟨x.1, Or.inr x.2⟩, fun {_ _} e => e⟩
      rintro ⟨x, hx⟩
      rcases hx with hxU | hxB0
      · obtain ⟨b, hb, hab⟩ := hB0_adj x hxU
        have hstep : (G.induce (U ∪ B0)).Adj (inc ⟨b, hb⟩) ⟨x, Or.inl hxU⟩ := hab.symm
        exact ((hB0_conn.preconnected ⟨b0, hb0⟩ ⟨b, hb⟩).map inc).trans hstep.reachable
      · exact (hB0_conn.preconnected ⟨b0, hb0⟩ ⟨x, hxB0⟩).map inc
    | some x => exact OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.singleton_conn G x.1
  obtain ⟨C⟩ := small W H hlt br hbr_disj hbr_conn (fun {_ _} e => e.2)
  refine ⟨fun v => if hv : v ∈ A ∪ (S \ U) then C (some ⟨v, hv⟩) else C none, ?_, C none, ?_⟩
  · intro x hx y hy hadj
    have hsplit : ∀ z ∈ A ∪ S, z ∈ U ∨ z ∈ A ∪ (S \ U) := fun z hz => by
      by_cases hzU : z ∈ U
      · exact Or.inl hzU
      · rcases hz with hzA | hzS
        · exact Or.inr (Or.inl hzA)
        · exact Or.inr (Or.inr ⟨hzS, hzU⟩)
    by_cases hx1 : x ∈ A ∪ (S \ U) <;> by_cases hy1 : y ∈ A ∪ (S \ U)
    · simp only [dif_pos hx1, dif_pos hy1]
      exact C.valid ⟨fun h => hadj.ne (congrArg Subtype.val (Option.some.inj h)), x, rfl, y, rfl, hadj⟩
    · simp only [dif_pos hx1, dif_neg hy1]
      have hyU : y ∈ U := (hsplit y hy).resolve_right hy1
      exact C.valid ⟨by simp, x, rfl, y, Or.inl hyU, hadj⟩
    · simp only [dif_neg hx1, dif_pos hy1]
      have hxU : x ∈ U := (hsplit x hx).resolve_right hx1
      exact C.valid ⟨by simp, x, Or.inl hxU, y, rfl, hadj⟩
    · have hxU : x ∈ U := (hsplit x hx).resolve_right hx1
      have hyU : y ∈ U := (hsplit y hy).resolve_right hy1
      exact (hU_ind x hxU y hyU hadj).elim
  · intro u hu
    have hnot : u ∉ A ∪ (S \ U) := fun h => Set.disjoint_left.mp hdisj_U_AS (Or.inl hu) h
    simp [hnot]


-- ============================================================================
-- Section 2: 4-Root Triangle-Free Kempe Routing (Self-Contained)
-- ============================================================================

-- A Kempe path between roots r i and r j in a properly colored graph F
private def HasKempePath {V : Type} (F : SimpleGraph V) {k : ℕ}
    (φ : V → Fin k) (u v : V) : Prop :=
  (F.induce {x : V | φ x = φ u ∨ φ x = φ v}).Reachable
    ⟨u, Or.inl rfl⟩ ⟨v, Or.inr rfl⟩

-- Routing a graph D on Fin n roots in an n-colored graph F
private def HasRootedModel {V : Type} (F : SimpleGraph V) {n : ℕ}
    (r : Fin n → V) (D : SimpleGraph (Fin n)) : Prop :=
  ∃ B : Fin n → Set V,
    (∀ i, r i ∈ B i) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, (F.induce (B i)).Connected) ∧
    (∀ i j, D.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, F.Adj x y)

-- Helper: a walk in F.induce P lifts to a walk in F.induce Q if P ⊆ Q
private lemma induced_reachable_mono {V : Type} {F : SimpleGraph V} {P Q : Set V}
    (hPQ : P ⊆ Q) {u v : V} (hu : u ∈ P) (hv : v ∈ P)
    (h : (F.induce P).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (F.induce Q).Reachable ⟨u, hPQ hu⟩ ⟨v, hPQ hv⟩ := by
  let inc : F.induce P →g F.induce Q := ⟨fun x => ⟨x.1, hPQ x.2⟩, fun {_ _} e => e⟩
  exact h.map inc

-- Helper: any vertex a ≠ v on a simple path p from u to v is reachable from u avoiding v!
private lemma path_avoid_end_reachable {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) {a : V} (ha : a ∈ p.support) (hav : a ≠ v) :
    (G.induce {z : V | z ∈ p.support ∧ z ≠ v}).Reachable
      ⟨u, p.start_mem_support, fun huv => by
        subst huv
        cases p with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at ha
          exact hav ha
        | @cons _ _ _ _ q =>
          have hnd := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 q.end_mem_support⟩
      ⟨a, ha, hav⟩ := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at ha
    exact (hav ha).elim
  | @cons x y z e q ih =>
    simp only [Walk.support_cons, List.mem_cons] at ha
    rcases ha with rfl | haq
    · exact Reachable.refl _
    · have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      have hxz : x ≠ z := fun h => hnd.1 (h ▸ q.end_mem_support)
      have hyz : y ≠ z := fun hyz => by
        subst hyz
        cases q with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at haq
          exact hav haq
        | @cons _ _ _ _ q2 =>
          have hnd2 := hp.of_cons.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd2
          exact hnd2.1 q2.end_mem_support
      have hstep : (G.induce {w : V | w ∈ (Walk.cons e q).support ∧ w ≠ z}).Adj
          ⟨x, List.mem_cons_self .., hxz⟩
          ⟨y, List.mem_cons_of_mem _ q.start_mem_support, hyz⟩ := e
      have hsub : {w : V | w ∈ q.support ∧ w ≠ z} ⊆ {w : V | w ∈ (Walk.cons e q).support ∧ w ≠ z} :=
        fun w ⟨hwq, hwz⟩ => ⟨List.mem_cons_of_mem _ hwq, hwz⟩
      exact hstep.reachable.trans (induced_reachable_mono hsub _ _ (ih hp.of_cons haq hav))

-- Helper: adding an isolated root (degree 0 in D)
private lemma route_isolated {n : ℕ}
    (ih : ∀ (V : Type) [Fintype V] (F : SimpleGraph V) (φ : V → Fin n) (r : Fin n → V)
      (D : SimpleGraph (Fin n)),
      (∀ i j k, D.Adj i j → D.Adj j k → ¬ D.Adj i k) →
      (∀ u v, F.Adj u v → φ u ≠ φ v) →
      (∀ i, φ (r i) = i) →
      (∀ i j, D.Adj i j → HasKempePath F φ (r i) (r j)) →
      HasRootedModel F r D)
    {V : Type} [Fintype V] (F : SimpleGraph V) (φ : V → Fin (n + 1)) (r : Fin (n + 1) → V)
    (D : SimpleGraph (Fin (n + 1)))
    (htf : ∀ i j k, D.Adj i j → D.Adj j k → ¬ D.Adj i k)
    (hprop : ∀ u v, F.Adj u v → φ u ≠ φ v)
    (hroot : ∀ i, φ (r i) = i)
    (hkempe : ∀ i j, D.Adj i j → HasKempePath F φ (r i) (r j))
    (x : Fin (n + 1)) (hdeg0 : ∀ y, ¬ D.Adj x y) :
    HasRootedModel F r D := by
  -- Bijection e : Fin n ≃ {i : Fin (n + 1) // i ≠ x}
  let e : Fin n ≃ {i : Fin (n + 1) // i ≠ x} :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])).symm
  let V' := {v : V // φ v ≠ x}
  let F' : SimpleGraph V' := F.induce {v : V | φ v ≠ x}
  let φ' : V' → Fin n := fun v => e.symm ⟨φ v.1, v.2⟩
  let r' : Fin n → V' := fun i => ⟨r (e i).1, by rw [hroot]; exact (e i).2⟩
  let D' : SimpleGraph (Fin n) :=
    { Adj := fun i j => D.Adj (e i).1 (e j).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => D.loopless.irrefl _ h⟩ }
  have htf' : ∀ i j k, D'.Adj i j → D'.Adj j k → ¬ D'.Adj i k :=
    fun i j k h1 h2 => htf (e i).1 (e j).1 (e k).1 h1 h2
  have hprop' : ∀ u v : V', F'.Adj u v → φ' u ≠ φ' v := by
    intro u v hadj h
    have heq : (⟨φ u.1, u.2⟩ : {i : Fin (n + 1) // i ≠ x}) = ⟨φ v.1, v.2⟩ := e.symm.injective h
    exact hprop u.1 v.1 hadj (congrArg Subtype.val heq)
  have hroot' : ∀ i : Fin n, φ' (r' i) = i := by
    intro i
    dsimp only [φ', r']
    have h : (⟨φ (r (e i).1), by rw [hroot]; exact (e i).2⟩ : {j : Fin (n + 1) // j ≠ x}) = e i :=
      Subtype.ext (hroot (e i).1)
    rw [h, Equiv.symm_apply_apply]
  have hkempe' : ∀ i j : Fin n, D'.Adj i j → HasKempePath F' φ' (r' i) (r' j) := by
    intro i j hij
    obtain ⟨p⟩ := hkempe (e i).1 (e j).1 hij
    -- Every vertex on p has color (e i).1 or (e j).1, both ≠ x!
    have hwalk : ∀ {a b : {z : V // φ z = φ (r (e i).1) ∨ φ z = φ (r (e j).1)}}
        (q : (F.induce {z : V | φ z = φ (r (e i).1) ∨ φ z = φ (r (e j).1)}).Walk a b),
        (F'.induce {z : V' | φ' z = φ' (r' i) ∨ φ' z = φ' (r' j)}).Reachable
          ⟨⟨a.1, by rcases a.2 with h | h <;> rw [h, hroot] <;> exact (e _).2⟩, by
            rcases a.2 with h | h
            · left; rw [hroot']; dsimp only [φ']; exact e.symm_apply_eq.mpr (Subtype.ext (h.trans (hroot _)))
            · right; rw [hroot']; dsimp only [φ']; exact e.symm_apply_eq.mpr (Subtype.ext (h.trans (hroot _)))⟩
          ⟨⟨b.1, by rcases b.2 with h | h <;> rw [h, hroot] <;> exact (e _).2⟩, by
            rcases b.2 with h | h
            · left; rw [hroot']; dsimp only [φ']; exact e.symm_apply_eq.mpr (Subtype.ext (h.trans (hroot _)))
            · right; rw [hroot']; dsimp only [φ']; exact e.symm_apply_eq.mpr (Subtype.ext (h.trans (hroot _)))⟩ := by
      intro a b q
      induction q with
      | nil => exact Reachable.refl _
      | @cons a c b edge q ihq =>
        have hed : (F'.induce {z : V' | φ' z = φ' (r' i) ∨ φ' z = φ' (r' j)}).Adj
            ⟨⟨a.1, by rcases a.2 with h | h <;> rw [h, hroot] <;> exact (e _).2⟩, by
              rcases a.2 with h | h
              · left; rw [hroot']; dsimp only [φ']; exact e.symm_apply_eq.mpr (Subtype.ext (h.trans (hroot _)))
              · right; rw [hroot']; dsimp only [φ']; exact e.symm_apply_eq.mpr (Subtype.ext (h.trans (hroot _)))⟩
            ⟨⟨c.1, by rcases c.2 with h | h <;> rw [h, hroot] <;> exact (e _).2⟩, by
              rcases c.2 with h | h
              · left; rw [hroot']; dsimp only [φ']; exact e.symm_apply_eq.mpr (Subtype.ext (h.trans (hroot _)))
              · right; rw [hroot']; dsimp only [φ']; exact e.symm_apply_eq.mpr (Subtype.ext (h.trans (hroot _)))⟩ := edge
        exact hed.reachable.trans ihq
    exact hwalk p
  obtain ⟨B', hB'r, hB'd, hB'c, hB'a⟩ := ih V' F' φ' r' D' htf' hprop' hroot' hkempe'
  let B : Fin (n + 1) → Set V := fun i =>
    if hi : i = x then {r x}
    else Subtype.val '' B' (e.symm ⟨i, hi⟩)
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [B]
    split_ifs with hi
    · subst hi; rfl
    · refine ⟨r' (e.symm ⟨i, hi⟩), hB'r _, ?_⟩
      dsimp only [r']; simp
  · intro i j hij
    dsimp only [B]
    by_cases hi : i = x <;> by_cases hj : j = x
    · exact (hij (hi.trans hj.symm)).elim
    · simp only [dif_pos hi, dif_neg hj]
      refine Set.disjoint_singleton_left.mpr ?_
      rintro ⟨v, _, hv⟩
      exact v.2 (hv.symm ▸ hroot x)
    · simp only [dif_neg hi, dif_pos hj]
      refine Set.disjoint_singleton_right.mpr ?_
      rintro ⟨v, _, hv⟩
      exact v.2 (hv.symm ▸ hroot x)
    · simp only [dif_neg hi, dif_neg hj]
      refine Set.disjoint_left.mpr ?_
      rintro v ⟨u1, hu1, rfl⟩ ⟨u2, hu2, hu12⟩
      have hne : e.symm ⟨i, hi⟩ ≠ e.symm ⟨j, hj⟩ := fun h =>
        hij (congrArg Subtype.val (e.symm.injective h))
      exact Set.disjoint_left.mp (hB'd _ _ hne) hu1 (Subtype.ext hu12 ▸ hu2)
  · intro i
    by_cases hi : i = x
    · have hB : B i = {r x} := dif_pos hi
      rw [hB]
      exact OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.singleton_conn F (r x)
    · have hB : B i = Subtype.val '' B' (e.symm ⟨i, hi⟩) := dif_neg hi
      rw [hB]
      let S' := B' (e.symm ⟨i, hi⟩)
      have hc := hB'c (e.symm ⟨i, hi⟩)
      obtain ⟨⟨v0, hv0⟩⟩ := hc.nonempty
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨v0.1, ⟨v0, hv0, rfl⟩⟩, ?_⟩
      rintro ⟨w, ⟨u, hu, rfl⟩⟩
      let inc : F'.induce S' →g F.induce (Subtype.val '' S') :=
        ⟨fun z => ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩, fun {_ _} edge => edge⟩
      exact (hc.preconnected ⟨v0, hv0⟩ ⟨u, hu⟩).map inc
  · intro i j hij
    have hi : i ≠ x := fun h => hdeg0 j (h ▸ hij)
    have hj : j ≠ x := fun h => hdeg0 i (h ▸ hij.symm)
    have hadj' : D'.Adj (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) := by
      dsimp only [D']; simpa using hij
    obtain ⟨u, hu, v, hv, huv⟩ := hB'a _ _ hadj'
    refine ⟨u.1, ?_, v.1, ?_, huv⟩
    · dsimp only [B]; rw [dif_neg hi]; exact ⟨u, hu, rfl⟩
    · dsimp only [B]; rw [dif_neg hj]; exact ⟨v, hv, rfl⟩

-- Helper: adding a pendant root (unique neighbor y in D)
private lemma route_pendant {n : ℕ}
    (ih : ∀ (V : Type) [Fintype V] (F : SimpleGraph V) (φ : V → Fin n) (r : Fin n → V)
      (D : SimpleGraph (Fin n)),
      (∀ i j k, D.Adj i j → D.Adj j k → ¬ D.Adj i k) →
      (∀ u v, F.Adj u v → φ u ≠ φ v) →
      (∀ i, φ (r i) = i) →
      (∀ i j, D.Adj i j → HasKempePath F φ (r i) (r j)) →
      HasRootedModel F r D)
    {V : Type} [Fintype V] (F : SimpleGraph V) (φ : V → Fin (n + 1)) (r : Fin (n + 1) → V)
    (D : SimpleGraph (Fin (n + 1)))
    (htf : ∀ i j k, D.Adj i j → D.Adj j k → ¬ D.Adj i k)
    (hprop : ∀ u v, F.Adj u v → φ u ≠ φ v)
    (hroot : ∀ i, φ (r i) = i)
    (hkempe : ∀ i j, D.Adj i j → HasKempePath F φ (r i) (r j))
    (x y : Fin (n + 1)) (hxy : D.Adj x y) (huniq : ∀ z, D.Adj x z → z = y) :
    HasRootedModel F r D := by
  have hxy_ne : x ≠ y := hxy.ne
  -- Take a simple (x, y)-Kempe path R from r x to r y
  obtain ⟨w_raw⟩ := hkempe x y hxy
  let R := w_raw.toPath
  have hR_ne : r x ≠ r y := fun h => hxy_ne (by rw [← hroot x, ← hroot y, h])
  let Z : Set V := {v : V | v ≠ r x ∧ ∃ h, (⟨v, h⟩ : {z : V // φ z = φ (r x) ∨ φ z = φ (r y)}) ∈ R.1.support}
  have hry_Z : r y ∈ Z := ⟨hR_ne.symm, Or.inr rfl, R.1.end_mem_support⟩
  -- Z is connected in F (R without its starting endpoint r x!)
  have hZ_conn : (F.induce Z).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨r y, hry_Z⟩, ?_⟩
    rintro ⟨v, hv_ne, hv_col, hv_mem⟩
    have hrev_mem : (⟨v, hv_col⟩ : {z : V // φ z = φ (r x) ∨ φ z = φ (r y)}) ∈ R.1.reverse.support := by
      rw [Walk.support_reverse]; exact List.mem_reverse.mpr hv_mem
    have hreach := path_avoid_end_reachable R.1.reverse R.2.reverse hrev_mem
      (fun h => hv_ne (congrArg Subtype.val h))
    let inc : (F.induce {z : V | φ z = φ (r x) ∨ φ z = φ (r y)}).induce
          {z | z ∈ R.1.reverse.support ∧ z ≠ ⟨r x, Or.inl rfl⟩} →g F.induce Z :=
      ⟨fun z => ⟨z.1.1, fun h => z.2.2 (Subtype.ext h), z.1.2,
          List.mem_reverse.mp (Walk.support_reverse R.1 ▸ z.2.1)⟩,
        fun {_ _} e => e⟩
    exact hreach.map inc
  -- Also r x has a neighbor in Z (the second vertex of R!)
  have hrx_adj_Z : ∃ z ∈ Z, F.Adj (r x) z := by
    have hstep : ∀ {a b : {z : V // φ z = φ (r x) ∨ φ z = φ (r y)}}
        (p : (F.induce {z : V | φ z = φ (r x) ∨ φ z = φ (r y)}).Walk a b),
        a.1 ≠ b.1 → ∃ z ∈ p.support, z.1 ≠ a.1 ∧ F.Adj a.1 z.1 := by
      intro a b p hab
      cases p with
      | nil => exact (hab rfl).elim
      | @cons _ z _ edge tail =>
        exact ⟨z, List.mem_cons_of_mem _ tail.start_mem_support, (induce_adj.mp edge).ne.symm, induce_adj.mp edge⟩
    obtain ⟨z, hz_mem, hz_ne, hadj⟩ := hstep R.1 hR_ne
    exact ⟨z.1, ⟨hz_ne, z.2, hz_mem⟩, hadj⟩
  -- Build contracted graph F' on V' := {v : V // (φ v ≠ x ∧ v ∉ Z) ∨ v = r y}
  let e : Fin n ≃ {i : Fin (n + 1) // i ≠ x} :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])).symm
  let V' := {v : V // (φ v ≠ x ∧ v ∉ Z) ∨ v = r y}
  have hry_V' : (φ (r y) ≠ x ∧ r y ∉ Z) ∨ r y = r y := Or.inr rfl
  let yV' : V' := ⟨r y, hry_V'⟩
  -- Map every vertex of {v : V // φ v ≠ x} into V'
  let proj : {v : V // φ v ≠ x} → V' := fun v =>
    if hv : v.1 ∈ Z then yV' else ⟨v.1, Or.inl ⟨v.2, hv⟩⟩
  let φ' : V' → Fin n := fun v => e.symm ⟨φ v.1, by
    rcases v.2 with ⟨h, _⟩ | h
    · exact h
    · rw [h, hroot]; exact hxy_ne.symm⟩
  -- Edges of F' are images of edges of F on {v : V // φ v ≠ x} under proj!
  let F' : SimpleGraph V' :=
    { Adj := fun u v => u ≠ v ∧
        ∃ (a b : {w : V // φ w ≠ x}), proj a = u ∧ proj b = v ∧ F.Adj a.1 b.1
      symm := ⟨fun u v h => ⟨h.1.symm, let ⟨a, b, ha, hb, eab⟩ := h.2; ⟨b, a, hb, ha, eab.symm⟩⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  -- Wait: check φ' is PROPER on F'!
  have hproj_col : ∀ a : {w : V // φ w ≠ x}, φ (proj a).1 = φ a.1 := by
    intro a
    dsimp only [proj]
    split_ifs with ha
    · -- a ∈ Z and φ a ≠ x, so φ a = y = φ (r y)!
      rcases ha.2.1 with hax | hay
      · exact (a.2 (hax.trans (hroot x))).elim
      · exact hay.symm
    · rfl
  have hprop' : ∀ u v : V', F'.Adj u v → φ' u ≠ φ' v := by
    intro u v ⟨_, a, b, ha, hb, eab⟩ hcol
    have heq : φ u.1 = φ v.1 := congrArg Subtype.val (e.symm.injective hcol)
    rw [← ha, ← hb, hproj_col a, hproj_col b] at heq
    exact hprop a.1 b.1 eab heq
  let r' : Fin n → V' := fun i => ⟨r (e i).1, by
    by_cases hiy : (e i).1 = y
    · right; rw [hiy]
    · left
      refine ⟨by rw [hroot]; exact (e i).2, fun hZ => ?_⟩
      rcases hZ.2.1 with h1 | h2
      · rw [hroot, hroot] at h1; exact (e i).2 h1
      · rw [hroot, hroot] at h2; exact hiy h2⟩
  have hroot' : ∀ i : Fin n, φ' (r' i) = i := by
    intro i
    dsimp only [φ', r']
    have hne : φ (r (e i).1) ≠ x := by rw [hroot]; exact (e i).2
    have h : (⟨φ (r (e i).1), hne⟩ : {j : Fin (n + 1) // j ≠ x}) = e i := Subtype.ext (hroot _)
    exact e.symm_apply_eq.mpr h
  let D' : SimpleGraph (Fin n) :=
    { Adj := fun i j => D.Adj (e i).1 (e j).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => D.loopless.irrefl _ h⟩ }
  have htf' : ∀ i j k, D'.Adj i j → D'.Adj j k → ¬ D'.Adj i k :=
    fun i j k h1 h2 => htf (e i).1 (e j).1 (e k).1 h1 h2
  have hkempe' : ∀ i j : Fin n, D'.Adj i j → HasKempePath F' φ' (r' i) (r' j) := by
    intro i j hij
    obtain ⟨p⟩ := hkempe (e i).1 (e j).1 hij
    have hproj_r : ∀ k : Fin n,
        proj ⟨r (e k).1, by rw [hroot]; exact (e k).2⟩ = r' k := by
      intro k
      apply Subtype.ext
      dsimp only [proj, r', yV']
      by_cases hZ : r (e k).1 ∈ Z
      · simp only [dif_pos hZ]
        rcases hZ.2.1 with h1 | h2
        · rw [hroot, hroot] at h1; exact ((e k).2 h1).elim
        · rw [hroot, hroot] at h2; rw [h2]
      · simp only [dif_neg hZ]
    have hwalk : ∀ {a b : {z : V // φ z = φ (r (e i).1) ∨ φ z = φ (r (e j).1)}}
        (q : (F.induce {z : V | φ z = φ (r (e i).1) ∨ φ z = φ (r (e j).1)}).Walk a b),
        let fa : V' := proj ⟨a.1, by rcases a.2 with h | h <;> rw [h, hroot] <;> exact (e _).2⟩
        let fb : V' := proj ⟨b.1, by rcases b.2 with h | h <;> rw [h, hroot] <;> exact (e _).2⟩
        (F'.induce {z : V' | φ' z = φ' (r' i) ∨ φ' z = φ' (r' j)}).Reachable
          ⟨fa, by
            show φ' fa = φ' (r' i) ∨ φ' fa = φ' (r' j)
            have hc : φ fa.1 = φ a.1 := hproj_col ⟨a.1, _⟩
            rcases a.2 with h | h
            · left; rw [hroot']; exact e.symm_apply_eq.mpr (Subtype.ext (hc.trans (h.trans (hroot _))))
            · right; rw [hroot']; exact e.symm_apply_eq.mpr (Subtype.ext (hc.trans (h.trans (hroot _))))⟩
          ⟨fb, by
            show φ' fb = φ' (r' i) ∨ φ' fb = φ' (r' j)
            have hc : φ fb.1 = φ b.1 := hproj_col ⟨b.1, _⟩
            rcases b.2 with h | h
            · left; rw [hroot']; exact e.symm_apply_eq.mpr (Subtype.ext (hc.trans (h.trans (hroot _))))
            · right; rw [hroot']; exact e.symm_apply_eq.mpr (Subtype.ext (hc.trans (h.trans (hroot _))))⟩ := by
      intro a b q
      induction q with
      | nil => exact Reachable.refl _
      | @cons a c b edge q ihq =>
        let pa := proj ⟨a.1, by rcases a.2 with h | h <;> rw [h, hroot] <;> exact (e _).2⟩
        let pc := proj ⟨c.1, by rcases c.2 with h | h <;> rw [h, hroot] <;> exact (e _).2⟩
        by_cases heq : pa = pc
        · have hsub : (⟨pa, by
              show φ' pa = φ' (r' i) ∨ φ' pa = φ' (r' j)
              have hc : φ pa.1 = φ a.1 := hproj_col ⟨a.1, _⟩
              rcases a.2 with h | h
              · left; rw [hroot']; exact e.symm_apply_eq.mpr (Subtype.ext (hc.trans (h.trans (hroot _))))
              · right; rw [hroot']; exact e.symm_apply_eq.mpr (Subtype.ext (hc.trans (h.trans (hroot _))))⟩ :
              {z : V' // φ' z = φ' (r' i) ∨ φ' z = φ' (r' j)}) =
              ⟨pc, by
                show φ' pc = φ' (r' i) ∨ φ' pc = φ' (r' j)
                have hc : φ pc.1 = φ c.1 := hproj_col ⟨c.1, _⟩
                rcases c.2 with h | h
                · left; rw [hroot']; exact e.symm_apply_eq.mpr (Subtype.ext (hc.trans (h.trans (hroot _))))
                · right; rw [hroot']; exact e.symm_apply_eq.mpr (Subtype.ext (hc.trans (h.trans (hroot _))))⟩ :=
            Subtype.ext heq
          dsimp only
          rw [show (⟨proj ⟨a.1, _⟩, _⟩ : {z : V' // φ' z = φ' (r' i) ∨ φ' z = φ' (r' j)}) =
              ⟨proj ⟨c.1, _⟩, _⟩ from hsub]
          exact ihq
        · have hadj' : F'.Adj pa pc := ⟨heq, ⟨a.1, _⟩, ⟨c.1, _⟩, rfl, rfl, induce_adj.mp edge⟩
          have hadj_ind : (F'.induce {z : V' | φ' z = φ' (r' i) ∨ φ' z = φ' (r' j)}).Adj
              ⟨pa, by
                show φ' pa = φ' (r' i) ∨ φ' pa = φ' (r' j)
                have hc : φ pa.1 = φ a.1 := hproj_col ⟨a.1, _⟩
                rcases a.2 with h | h
                · left; rw [hroot']; exact e.symm_apply_eq.mpr (Subtype.ext (hc.trans (h.trans (hroot _))))
                · right; rw [hroot']; exact e.symm_apply_eq.mpr (Subtype.ext (hc.trans (h.trans (hroot _))))⟩
              ⟨pc, by
                show φ' pc = φ' (r' i) ∨ φ' pc = φ' (r' j)
                have hc : φ pc.1 = φ c.1 := hproj_col ⟨c.1, _⟩
                rcases c.2 with h | h
                · left; rw [hroot']; exact e.symm_apply_eq.mpr (Subtype.ext (hc.trans (h.trans (hroot _))))
                · right; rw [hroot']; exact e.symm_apply_eq.mpr (Subtype.ext (hc.trans (h.trans (hroot _))))⟩ :=
            induce_adj.mpr hadj'
          exact hadj_ind.reachable.trans ihq
    have hr := hwalk p
    dsimp only at hr
    show (F'.induce {z : V' | φ' z = φ' (r' i) ∨ φ' z = φ' (r' j)}).Reachable
      ⟨r' i, Or.inl rfl⟩ ⟨r' j, Or.inr rfl⟩
    convert hr using 1
    · exact (Subtype.ext (hproj_r i)).symm
    · exact (Subtype.ext (hproj_r j)).symm
  obtain ⟨B', hB'r, hB'd, hB'c, hB'a⟩ := ih V' F' φ' r' D' htf' hprop' hroot' hkempe'
  -- Lift B' to F by expanding yV' ↦ Z!
  let liftSet : Set V' → Set V := fun S' =>
    (Subtype.val '' (S' \ {yV'})) ∪ (if yV' ∈ S' then Z else ∅)
  let B : Fin (n + 1) → Set V := fun i =>
    if hi : i = x then {r x}
    else liftSet (B' (e.symm ⟨i, hi⟩))
  have hy_idx : r' (e.symm ⟨y, hxy_ne.symm⟩) = yV' := by
    apply Subtype.ext; dsimp only [r', yV']; simp
  have hmem_lift : ∀ {S' : Set V'} {a : {w : V // φ w ≠ x}}, proj a ∈ S' → a.1 ∈ liftSet S' := by
    intro S' a ha
    dsimp only [liftSet]
    by_cases haZ : a.1 ∈ Z
    · right
      have hp : proj a = yV' := dif_pos haZ
      rw [hp] at ha
      rw [if_pos ha]; exact haZ
    · left
      have hp : proj a = ⟨a.1, Or.inl ⟨a.2, haZ⟩⟩ := dif_neg haZ
      rw [hp] at ha
      refine ⟨⟨a.1, Or.inl ⟨a.2, haZ⟩⟩, ⟨ha, ?_⟩, rfl⟩
      intro heq
      have h1 : a.1 = r y := congrArg Subtype.val heq
      exact haZ (h1 ▸ hry_Z)
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · -- r i ∈ B i
    intro i
    dsimp only [B]
    split_ifs with hi
    · subst hi; rfl
    · have hr_mem := hB'r (e.symm ⟨i, hi⟩)
      have hproj_ri : proj ⟨r i, by rw [hroot]; exact hi⟩ = r' (e.symm ⟨i, hi⟩) := by
        apply Subtype.ext
        dsimp only [proj, r', yV']
        by_cases hZ : r i ∈ Z
        · simp only [dif_pos hZ]
          rcases hZ.2.1 with h1 | h2
          · rw [hroot, hroot] at h1; exact (hi h1).elim
          · rw [hroot, hroot] at h2
            have heq : (e (e.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (e.apply_symm_apply _)
            rw [heq, h2]
        · simp only [dif_neg hZ]
          have heq : (e (e.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (e.apply_symm_apply _)
          rw [heq]
      exact hmem_lift (hproj_ri.symm ▸ hr_mem)
  · -- pairwise disjoint
    intro i j hij
    dsimp only [B]
    by_cases hi : i = x <;> by_cases hj : j = x
    · exact (hij (hi.trans hj.symm)).elim
    · simp only [dif_pos hi, dif_neg hj]
      refine Set.disjoint_singleton_left.mpr ?_
      rintro (⟨v, ⟨_, hvne⟩, hvx⟩ | hZ)
      · rcases v.2 with ⟨hvx', _⟩ | hvy
        · exact hvx' (hvx.symm ▸ hroot x)
        · exact hvne (Subtype.ext hvy)
      · split_ifs at hZ with hmem
        · exact hZ.1 rfl
        · exact hZ
    · simp only [dif_neg hi, dif_pos hj]
      refine Set.disjoint_singleton_right.mpr ?_
      rintro (⟨v, ⟨_, hvne⟩, hvx⟩ | hZ)
      · rcases v.2 with ⟨hvx', _⟩ | hvy
        · exact hvx' (hvx.symm ▸ hroot x)
        · exact hvne (Subtype.ext hvy)
      · split_ifs at hZ with hmem
        · exact hZ.1 rfl
        · exact hZ
    · simp only [dif_neg hi, dif_neg hj]
      have hne : e.symm ⟨i, hi⟩ ≠ e.symm ⟨j, hj⟩ := fun h =>
        hij (congrArg Subtype.val (e.symm.injective h))
      have hd := hB'd _ _ hne
      refine Set.disjoint_left.mpr ?_
      intro v hvi hvj
      rcases hvi with ⟨u1, ⟨hu1, hu1_ne⟩, rfl⟩ | hZ1
      · rcases hvj with ⟨u2, ⟨hu2, _⟩, hu12⟩ | hZ2
        · exact Set.disjoint_left.mp hd hu1 (Subtype.ext hu12 ▸ hu2)
        · split_ifs at hZ2 with hyj
          · rcases u1.2 with ⟨_, hnotZ⟩ | hu1y
            · exact hnotZ hZ2
            · exact hu1_ne (Subtype.ext hu1y)
          · exact hZ2
      · split_ifs at hZ1 with hyi
        · rcases hvj with ⟨u2, ⟨_, hu2_ne⟩, hu2eq⟩ | hZ2
          · rcases u2.2 with ⟨_, hnotZ⟩ | hu2y
            · exact hnotZ (hu2eq ▸ hZ1)
            · exact hu2_ne (Subtype.ext hu2y)
          · split_ifs at hZ2 with hyj
            · exact Set.disjoint_left.mp hd hyi hyj
            · exact hZ2
        · exact hZ1
  · -- connected
    intro i
    by_cases hi : i = x
    · have hB : B i = {r x} := dif_pos hi
      rw [hB]
      exact OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.singleton_conn F (r x)
    · have hB : B i = liftSet (B' (e.symm ⟨i, hi⟩)) := dif_neg hi
      rw [hB]
      let S' := B' (e.symm ⟨i, hi⟩)
      have hc := hB'c (e.symm ⟨i, hi⟩)
      let br' : S' → Set V := fun u => if u.1 = yV' then Z else {u.1.1}
      have hbr'_conn : ∀ u : S', (F.induce (br' u)).Connected := fun u => by
        by_cases hu : u.1 = yV'
        · have hbu : br' u = Z := if_pos hu
          rw [hbu]; exact hZ_conn
        · have hbu : br' u = {u.1.1} := if_neg hu
          rw [hbu]; exact OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.singleton_conn F u.1.1
      have hbr'_edge : ∀ ⦃u v : S'⦄, (F'.induce S').Adj u v →
          ∃ a ∈ br' u, ∃ b ∈ br' v, F.Adj a b := by
        intro u v huv
        obtain ⟨_, a, b, ha, hb, eab⟩ := induce_adj.mp huv
        refine ⟨a.1, ?_, b.1, ?_, eab⟩
        · dsimp only [br']; split_ifs with hu
          · rw [hu] at ha; dsimp only [proj] at ha
            split_ifs at ha with haZ
            · exact haZ
            · exact (congrArg Subtype.val ha) ▸ hry_Z
          · dsimp only [proj] at ha
            split_ifs at ha with haZ
            · exact (hu ha.symm).elim
            · exact congrArg Subtype.val ha
        · dsimp only [br']; split_ifs with hv
          · rw [hv] at hb; dsimp only [proj] at hb
            split_ifs at hb with hbZ
            · exact hbZ
            · exact (congrArg Subtype.val hb) ▸ hry_Z
          · dsimp only [proj] at hb
            split_ifs at hb with hbZ
            · exact (hv hb.symm).elim
            · exact congrArg Subtype.val hb
      have heq_set : {w : V | ∃ u : S', u ∈ (Set.univ : Set S') ∧ w ∈ br' u} = liftSet S' := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, liftSet, Set.mem_union,
          Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨u, hu⟩, hw⟩
          dsimp only [br'] at hw
          split_ifs at hw with huy
          · right; rw [if_pos (huy ▸ hu)]; exact hw
          · left; exact ⟨u, ⟨hu, huy⟩, hw.symm⟩
        · rintro (⟨u, ⟨hu, huy⟩, rfl⟩ | hZ)
          · exact ⟨⟨u, hu⟩, by dsimp only [br']; rw [if_neg huy]; rfl⟩
          · split_ifs at hZ with hyS
            · exact ⟨⟨yV', hyS⟩, by dsimp only [br']; rw [if_pos rfl]; exact hZ⟩
            · exact hZ.elim
      have huniv_conn : ((F'.induce S').induce (Set.univ : Set S')).Connected := by
        let equiv : (F'.induce S').induce (Set.univ : Set S') ≃g F'.induce S' :=
          { toFun := Subtype.val
            invFun := fun u => ⟨u, trivial⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        exact equiv.connected_iff.mpr hc
      have hjoin := OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.join_connected
        br' hbr'_conn hbr'_edge Set.univ huniv_conn
      rwa [heq_set] at hjoin
  · -- edges of D represented
    intro i j hij
    by_cases hi : i = x
    · have hj : j = y := huniq j (hi ▸ hij)
      obtain ⟨z, hzZ, hxz⟩ := hrx_adj_Z
      refine ⟨r x, by dsimp only [B]; rw [dif_pos hi]; rfl, z, ?_, hxz⟩
      dsimp only [B]; rw [hj, dif_neg hxy_ne.symm]
      right
      have hy_mem : yV' ∈ B' (e.symm ⟨y, hxy_ne.symm⟩) := hy_idx ▸ hB'r (e.symm ⟨y, hxy_ne.symm⟩)
      rw [if_pos hy_mem]; exact hzZ
    · by_cases hj : j = x
      · have hi' : i = y := huniq i (hj ▸ hij.symm)
        obtain ⟨z, hzZ, hxz⟩ := hrx_adj_Z
        refine ⟨z, ?_, r x, by dsimp only [B]; rw [dif_pos hj]; rfl, hxz.symm⟩
        dsimp only [B]; rw [hi', dif_neg hxy_ne.symm]
        right
        have hy_mem : yV' ∈ B' (e.symm ⟨y, hxy_ne.symm⟩) := hy_idx ▸ hB'r (e.symm ⟨y, hxy_ne.symm⟩)
        rw [if_pos hy_mem]; exact hzZ
      · have hadj' : D'.Adj (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) := by
          dsimp only [D']; simpa using hij
        obtain ⟨u, hu, v, hv, ⟨_, a, b, ha, hb, eab⟩⟩ := hB'a _ _ hadj'
        refine ⟨a.1, ?_, b.1, ?_, eab⟩
        · dsimp only [B]; rw [dif_neg hi]; exact hmem_lift (ha.symm ▸ hu)
        · dsimp only [B]; rw [dif_neg hj]; exact hmem_lift (hb.symm ▸ hv)


-- ============================================================================
-- Section 2b: Routing a 4-Cycle and All Triangle-Free Graphs on ≤ 4 Roots
-- ============================================================================

-- Helper: alternating-color simple path with distinct end colors has equal counts of both colors
private lemma alternating_path_card_eq {V : Type} [Fintype V] {F : SimpleGraph V}
    {φ : V → Fin 4} (hprop : ∀ u v, F.Adj u v → φ u ≠ φ v)
    {c1 c2 : Fin 4} (hc : c1 ≠ c2)
    {u v : {x : V // φ x = c1 ∨ φ x = c2}}
    (p : (F.induce {x : V | φ x = c1 ∨ φ x = c2}).Walk u v)
    (hu : φ u.1 = c1) (hv : φ v.1 = c2) :
    (p.support.filter (fun z => decide (φ z.1 = c1))).length =
    (p.support.filter (fun z => decide (φ z.1 = c2))).length := by
  suffices hgen : ∀ {a b : {x : V // φ x = c1 ∨ φ x = c2}}
      (q : (F.induce {x : V | φ x = c1 ∨ φ x = c2}).Walk a b),
      (if φ a.1 = c2 then 1 else 0) + (if φ b.1 = c2 then 1 else 0) +
      2 * (q.support.filter (fun z => decide (φ z.1 = c1))).length =
      (if φ a.1 = c1 then 1 else 0) + (if φ b.1 = c1 then 1 else 0) +
      2 * (q.support.filter (fun z => decide (φ z.1 = c2))).length by
    have h := hgen p
    simp only [hu, hv, hc, hc.symm, ↓reduceIte] at h
    omega
  intro a b q
  induction q with
  | @nil a =>
    simp only [Walk.support_nil, List.filter_cons, List.filter_nil]
    rcases a.2 with h1 | h2
    · simp [h1, hc]
    · simp [h2, hc.symm]
  | @cons a w b e q ih =>
    simp only [Walk.support_cons, List.filter_cons]
    have hne : φ a.1 ≠ φ w.1 := hprop a.1 w.1 (induce_adj.mp e)
    rcases a.2 with ha1 | ha2 <;> rcases w.2 with hw1 | hw2
    · exact (hne (ha1.trans hw1.symm)).elim
    · simp only [ha1, hw2, hc, hc.symm, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] at ih ⊢
      omega
    · simp only [ha2, hw1, hc, hc.symm, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] at ih ⊢
      omega
    · exact (hne (ha2.trans hw2.symm)).elim

-- Helper: splitting a simple path at an internal vertex w into prefix (u -> a) and suffix (b -> v) avoiding w!
private lemma path_split_internal {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) {w : V} (hw : w ∈ p.support) (hwu : w ≠ u) (hwv : w ≠ v) :
    ∃ (a b : V) (p1 : G.Walk u a) (p2 : G.Walk b v),
      a ≠ b ∧ G.Adj a w ∧ G.Adj w b ∧
      (∀ z ∈ p1.support, z ≠ w) ∧ (∀ z ∈ p2.support, z ≠ w) := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact (hwu hw).elim
  | @cons x y z e q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hq
    · exact (hwu rfl).elim
    · by_cases hwy : w = y
      · subst hwy
        cases q with
        | nil => exact (hwv rfl).elim
        | @cons _ t _ e2 q2 =>
          have hnodup := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
          have hxt : x ≠ t := fun h => hnodup.1 (Or.inr (h ▸ q2.start_mem_support))
          have hq2_avoid : ∀ s ∈ q2.support, s ≠ w := fun s hs hsw =>
            hnodup.2.1 (hsw ▸ hs)
          refine ⟨x, t, Walk.nil, q2, hxt, e, e2, ?_, hq2_avoid⟩
          intro s hs
          simp only [Walk.support_nil, List.mem_singleton] at hs
          exact hs ▸ e.ne
      · obtain ⟨a, b, p1, p2, hab, haw, hwb, hp1, hp2⟩ := ih hp.of_cons hq hwy hwv
        refine ⟨a, b, Walk.cons e p1, p2, hab, haw, hwb, ?_, hp2⟩
        intro s hs
        simp only [Walk.support_cons, List.mem_cons] at hs
        rcases hs with rfl | hs1
        · exact hwu.symm
        · exact hp1 s hs1

-- Helper: any two interior vertices of a simple path are reachable in the interior!
private lemma path_interior_reachable {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) {a b : V}
    (ha : a ∈ p.support) (hau : a ≠ u) (hav : a ≠ v)
    (hb : b ∈ p.support) (hbu : b ≠ u) (hbv : b ≠ v) :
    (G.induce {z : V | z ∈ p.support ∧ z ≠ u ∧ z ≠ v}).Reachable
      ⟨a, ha, hau, hav⟩ ⟨b, hb, hbu, hbv⟩ := by
  cases p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at ha
    exact (hau ha).elim
  | @cons _ y _ e q =>
    simp only [Walk.support_cons, List.mem_cons] at ha hb
    have haq : a ∈ q.support := ha.resolve_left hau
    have hbq : b ∈ q.support := hb.resolve_left hbu
    have hnd := hp.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at hnd
    have hsub : {z : V | z ∈ q.support ∧ z ≠ v} ⊆
        {z : V | z ∈ (Walk.cons e q).support ∧ z ≠ u ∧ z ≠ v} := fun z ⟨hzq, hzv⟩ =>
      ⟨List.mem_cons_of_mem _ hzq, fun hzu => hnd.1 (hzu ▸ hzq), hzv⟩
    have hra := induced_reachable_mono hsub _ _ (path_avoid_end_reachable q hp.of_cons haq hav)
    have hrb := induced_reachable_mono hsub _ _ (path_avoid_end_reachable q hp.of_cons hbq hbv)
    exact hra.symm.trans hrb

-- Route a 4-cycle on 4 rainbow roots using only their 4 colors!
private lemma route_cycle4_aux :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V] (F : SimpleGraph V) (φ : V → Fin 4) (r : Fin 4 → V),
      Fintype.card V = n →
      (∀ u v, F.Adj u v → φ u ≠ φ v) →
      (∀ i, φ (r i) = i) →
      (∀ i : Fin 4, HasKempePath F φ (r i) (r (i + 1))) →
      ∃ B : Fin 4 → Set V,
        (∀ i, r i ∈ B i) ∧
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
        (∀ i, (F.induce (B i)).Connected) ∧
        (∀ i : Fin 4, ∃ x ∈ B i, ∃ y ∈ B (i + 1), F.Adj x y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V instV F φ r hcard hprop hroot hkempe
    -- Choose one simple Kempe path P i from r i to r (i + 1) for each i : Fin 4
    have hpath : ∀ i : Fin 4, ∃ p : (F.induce {x : V | φ x = i ∨ φ x = i + 1}).Walk
        ⟨r i, Or.inl (hroot i)⟩ ⟨r (i + 1), Or.inr (hroot (i + 1))⟩, p.IsPath := by
      intro i
      obtain ⟨w⟩ := hkempe i
      have heq : {x : V | φ x = φ (r i) ∨ φ x = φ (r (i + 1))} = {x : V | φ x = i ∨ φ x = i + 1} := by
        simp only [hroot]
      let f : F.induce {x : V | φ x = φ (r i) ∨ φ x = φ (r (i + 1))} →g
              F.induce {x : V | φ x = i ∨ φ x = i + 1} :=
        ⟨fun z => ⟨z.1, heq ▸ z.2⟩, fun {_ _} e => e⟩
      exact ⟨(w.map f).toPath.1, (w.map f).toPath.2⟩
    choose P hP using hpath
    let onPath (i : Fin 4) (v : V) : Prop :=
      ∃ h : φ v = i ∨ φ v = i + 1, (⟨v, h⟩ : {x : V // φ x = i ∨ φ x = i + 1}) ∈ (P i).support
    -- Case 1: Some vertex v is NOT on any P i -> delete v and induct!
    by_cases hunused : ∃ v : V, ∀ i : Fin 4, ¬ onPath i v
    · obtain ⟨v, hv⟩ := hunused
      have hv_nonroot : ∀ i : Fin 4, v ≠ r i := by
        intro i h; subst h
        exact hv i ⟨Or.inl (hroot i), (P i).start_mem_support⟩
      let V' := {z : V // z ≠ v}
      let F' := F.induce {z : V | z ≠ v}
      have hcard' : Fintype.card V' < n := by
        rw [← hcard]; exact Fintype.card_subtype_lt (p := fun z => z ≠ v) (x := v) (fun h => h rfl)
      let r' : Fin 4 → V' := fun i => ⟨r i, (hv_nonroot i).symm⟩
      have hkempe' : ∀ i : Fin 4, HasKempePath F' (fun z => φ z.1) (r' i) (r' (i + 1)) := by
        intro i
        have havoid : ∀ z ∈ (P i).support, z.1 ≠ v := fun z hz hzv =>
          hv i ⟨hzv ▸ z.2, hzv ▸ hz⟩
        have hwalk : ∀ {a b : {x : V // φ x = i ∨ φ x = i + 1}}
            (q : (F.induce {x : V | φ x = i ∨ φ x = i + 1}).Walk a b)
            (hq : ∀ z ∈ q.support, z.1 ≠ v),
            (F'.induce {z : V' | φ z.1 = φ (r' i).1 ∨ φ z.1 = φ (r' (i + 1)).1}).Reachable
              ⟨⟨a.1, hq a q.start_mem_support⟩, by show φ a.1 = φ (r' i).1 ∨ φ a.1 = φ (r' (i + 1)).1; simpa only [r', hroot] using a.2⟩
              ⟨⟨b.1, hq b q.end_mem_support⟩, by show φ b.1 = φ (r' i).1 ∨ φ b.1 = φ (r' (i + 1)).1; simpa only [r', hroot] using b.2⟩ := by
          intro a b q
          induction q with
          | nil => intro _; exact Reachable.refl _
          | @cons a c b edge q ihq =>
            intro hq
            have hadj : (F'.induce {z : V' | φ z.1 = φ (r' i).1 ∨ φ z.1 = φ (r' (i + 1)).1}).Adj
                ⟨⟨a.1, hq a (List.mem_cons_self ..)⟩, by show φ a.1 = φ (r' i).1 ∨ φ a.1 = φ (r' (i + 1)).1; simpa only [r', hroot] using a.2⟩
                ⟨⟨c.1, hq c (List.mem_cons_of_mem _ q.start_mem_support)⟩, by show φ c.1 = φ (r' i).1 ∨ φ c.1 = φ (r' (i + 1)).1; simpa only [r', hroot] using c.2⟩ := edge
            exact hadj.reachable.trans (ihq (fun z hz => hq z (List.mem_cons_of_mem _ hz)))
        exact hwalk (P i) havoid
      obtain ⟨B', hB'r, hB'd, hB'c, hB'a⟩ := ih (Fintype.card V') hcard' V' F' (fun z => φ z.1) r' rfl
        (fun u w e => hprop u.1 w.1 e) (fun i => hroot i) hkempe'
      refine ⟨fun i => Subtype.val '' B' i, fun i => ⟨r' i, hB'r i, rfl⟩, ?_, ?_, ?_⟩
      · intro i j hij
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
        exact Set.disjoint_left.mp (hB'd i j hij) ha (Subtype.ext hab ▸ hb)
      · intro i
        obtain ⟨⟨u0, hu0⟩⟩ := (hB'c i).nonempty
        refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u0.1, ⟨u0, hu0, rfl⟩⟩, ?_⟩
        rintro ⟨w, ⟨u, hu, rfl⟩⟩
        let inc : F'.induce (B' i) →g F.induce (Subtype.val '' B' i) :=
          ⟨fun z => ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩, fun {_ _} e => e⟩
        exact ((hB'c i).preconnected ⟨u0, hu0⟩ ⟨u, hu⟩).map inc
      · intro i
        obtain ⟨x, hx, y, hy, e⟩ := hB'a i
        exact ⟨x.1, ⟨x, hx, rfl⟩, y.1, ⟨y, hy, rfl⟩, e⟩
    -- Every vertex lies on at least one P i!
    push Not at hunused
    -- Case 2: Some nonroot v of color c lies on ONLY ONE of P (c - 1) and P c -> suppress v!
    by_cases hsingle : ∃ v : V, (∀ i, v ≠ r i) ∧ (¬ onPath (φ v - 1) v ∨ ¬ onPath (φ v) v)
    · obtain ⟨v, hv_nr, hv_miss⟩ := hsingle
      let c := φ v
      have hv_on_either : onPath (c - 1) v ∨ onPath c v := by
        obtain ⟨k, hk⟩ := hunused v
        rcases hk.1 with h1 | h2
        · right; have hk_eq : k = c := h1.symm; subst hk_eq; exact hk
        · left
          have hk_eq : k = c - 1 := by
            have : k + 1 = c := h2.symm
            calc k = (k + 1) - 1 := by abel
              _ = c - 1 := by rw [this]
          subst hk_eq; exact hk
      have hk_exists : ∃ k : Fin 4, onPath k v ∧ (∀ m : Fin 4, m ≠ k → ¬ onPath m v) := by
        rcases hv_miss with hmiss_prev | hmiss_cur
        · refine ⟨c, hv_on_either.resolve_left hmiss_prev, fun m hmk hm => ?_⟩
          rcases hm.1 with h1 | h2
          · exact hmk h1.symm
          · have hm_eq : m = c - 1 := by
              have : m + 1 = c := h2.symm
              calc m = (m + 1) - 1 := by abel
                _ = c - 1 := by rw [this]
            exact hmiss_prev (hm_eq ▸ hm)
        · refine ⟨c - 1, hv_on_either.resolve_right hmiss_cur, fun m hmk hm => ?_⟩
          rcases hm.1 with h1 | h2
          · exact hmiss_cur (h1.symm ▸ hm)
          · have hm_eq : m = c - 1 := by
              have : m + 1 = c := h2.symm
              calc m = (m + 1) - 1 := by abel
                _ = c - 1 := by rw [this]
            exact hmk hm_eq
      obtain ⟨k, ⟨hvc, hvm⟩, hv_only⟩ := hk_exists
      have hv_ne_start : (⟨v, hvc⟩ : {x : V // φ x = k ∨ φ x = k + 1}) ≠ ⟨r k, Or.inl (hroot k)⟩ :=
        fun h => hv_nr k (congrArg Subtype.val h)
      have hv_ne_end : (⟨v, hvc⟩ : {x : V // φ x = k ∨ φ x = k + 1}) ≠ ⟨r (k + 1), Or.inr (hroot (k + 1))⟩ :=
        fun h => hv_nr (k + 1) (congrArg Subtype.val h)
      obtain ⟨p0, q0, wp1, wp2, hpq_ne, hpv, hvq, hwp1, hwp2⟩ :=
        path_split_internal (P k) (hP k) hvm hv_ne_start hv_ne_end
      have hp_col : φ p0.1 = φ q0.1 := by
        have h1 := hprop p0.1 v (induce_adj.mp hpv)
        have h2 := hprop v q0.1 (induce_adj.mp hvq)
        rcases hvc with hc1 | hc2 <;> rcases p0.2 with hp1 | hp2 <;> rcases q0.2 with hq1 | hq2 <;>
          first | exact (h1 (hp1.trans hc1.symm)).elim | exact (h1 (hp2.trans hc2.symm)).elim |
                  exact (h2 (hc1.trans hq1.symm)).elim | exact (h2 (hc2.trans hq2.symm)).elim |
                  exact hp1.trans hq1.symm | exact hp2.trans hq2.symm
      let keep : V := if q0.1 = r (φ p0.1) then q0.1 else p0.1
      let drop : V := if q0.1 = r (φ p0.1) then p0.1 else q0.1
      have hkd_ne : keep ≠ drop := by
        dsimp only [keep, drop]; split_ifs
        · exact fun h => hpq_ne (Subtype.ext h.symm)
        · exact fun h => hpq_ne (Subtype.ext h)
      have hkeep_col : φ keep = φ p0.1 := by
        dsimp only [keep]; split_ifs; exact hp_col.symm; rfl
      have hdrop_col : φ drop = φ p0.1 := by
        dsimp only [drop]; split_ifs; rfl; exact hp_col.symm
      have hkeep_adj_v : F.Adj keep v := by
        dsimp only [keep]; split_ifs
        · exact (induce_adj.mp hvq).symm
        · exact induce_adj.mp hpv
      have hdrop_adj_v : F.Adj drop v := by
        dsimp only [drop]; split_ifs
        · exact induce_adj.mp hpv
        · exact (induce_adj.mp hvq).symm
      have hdrop_nr : ∀ i : Fin 4, drop ≠ r i := by
        intro i h
        have hi : i = φ p0.1 := by rw [← hroot i, ← h, hdrop_col]
        subst hi
        dsimp only [drop] at h
        split_ifs at h with hq
        · exact hpq_ne (Subtype.ext (h.trans hq.symm))
        · exact hq h
      let V' := {z : V // z ≠ v ∧ z ≠ drop}
      have hkeep_V' : keep ≠ v ∧ keep ≠ drop := ⟨hkeep_adj_v.ne, hkd_ne⟩
      let keepV' : V' := ⟨keep, hkeep_V'⟩
      have hcard' : Fintype.card V' < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (p := fun z => z ≠ v ∧ z ≠ drop) (x := v) (fun h => h.1 rfl)
      let f : {z : V // z ≠ v} → V' := fun z =>
        if hz : z.1 = drop then keepV' else ⟨z.1, z.2, hz⟩
      have hf_col : ∀ z : {z : V // z ≠ v}, φ (f z).1 = φ z.1 := by
        intro z; dsimp only [f, keepV']; split_ifs with hz
        · rw [hz, hkeep_col, hdrop_col]
        · rfl
      have hf_p0 : f ⟨p0.1, (induce_adj.mp hpv).ne⟩ = keepV' := by
        by_cases hq : q0.1 = r (φ p0.1)
        · exact dif_pos (by simp [drop, hq])
        · have hne : p0.1 ≠ drop := by simp [drop, hq]; exact fun h => hpq_ne (Subtype.ext h)
          apply Subtype.ext
          rw [show f ⟨p0.1, (induce_adj.mp hpv).ne⟩ = ⟨p0.1, (induce_adj.mp hpv).ne, hne⟩ from dif_neg hne]
          simp [keepV', keep, hq]
      have hf_q0 : f ⟨q0.1, (induce_adj.mp hvq).ne.symm⟩ = keepV' := by
        by_cases hq : q0.1 = r (φ p0.1)
        · have hne : q0.1 ≠ drop := by
            dsimp only [drop]; rw [if_pos hq]; exact fun h => hpq_ne (Subtype.ext h.symm)
          apply Subtype.ext
          rw [show f ⟨q0.1, (induce_adj.mp hvq).ne.symm⟩ = ⟨q0.1, (induce_adj.mp hvq).ne.symm, hne⟩ from dif_neg hne]
          simp [keepV', keep, hq]
        · exact dif_pos (by simp [drop, hq])
      let F' : SimpleGraph V' :=
        { Adj := fun u w => u ≠ w ∧ ∃ (a b : {z : V // z ≠ v}), f a = u ∧ f b = w ∧ F.Adj a.1 b.1
          symm := ⟨fun u w h => ⟨h.1.symm, let ⟨a, b, ha, hb, e⟩ := h.2; ⟨b, a, hb, ha, e.symm⟩⟩⟩
          loopless := ⟨fun u h => h.1 rfl⟩ }
      have hprop' : ∀ u w : V', F'.Adj u w → φ u.1 ≠ φ w.1 := by
        intro u w ⟨_, a, b, ha, hb, e⟩ hcol
        rw [← ha, ← hb, hf_col a, hf_col b] at hcol
        exact hprop a.1 b.1 e hcol
      let r' : Fin 4 → V' := fun i => ⟨r i, (hv_nr i).symm, (hdrop_nr i).symm⟩
      have hkempe' : ∀ i : Fin 4, HasKempePath F' (fun z => φ z.1) (r' i) (r' (i + 1)) := by
        intro i
        have hlift_walk : ∀ {a b : {x : V // φ x = i ∨ φ x = i + 1}}
            (q : (F.induce {x : V | φ x = i ∨ φ x = i + 1}).Walk a b)
            (hq : ∀ z ∈ q.support, z.1 ≠ v),
            (F'.induce {z : V' | φ z.1 = φ (r' i).1 ∨ φ z.1 = φ (r' (i + 1)).1}).Reachable
              ⟨f ⟨a.1, hq a q.start_mem_support⟩, by
                show φ (f ⟨a.1, hq a q.start_mem_support⟩).1 = φ (r' i).1 ∨
                  φ (f ⟨a.1, hq a q.start_mem_support⟩).1 = φ (r' (i + 1)).1
                rw [hf_col]; have ha2 : φ a.1 = i ∨ φ a.1 = i + 1 := a.2
                simpa only [r', hroot] using ha2⟩
              ⟨f ⟨b.1, hq b q.end_mem_support⟩, by
                show φ (f ⟨b.1, hq b q.end_mem_support⟩).1 = φ (r' i).1 ∨
                  φ (f ⟨b.1, hq b q.end_mem_support⟩).1 = φ (r' (i + 1)).1
                rw [hf_col]; have hb2 : φ b.1 = i ∨ φ b.1 = i + 1 := b.2
                simpa only [r', hroot] using hb2⟩ := by
          intro a b q
          induction q with
          | nil => intro _; exact Reachable.refl _
          | @cons a w b edge q ihq =>
            intro hq
            let fa := f ⟨a.1, hq a (List.mem_cons_self ..)⟩
            let fw := f ⟨w.1, hq w (List.mem_cons_of_mem _ q.start_mem_support)⟩
            by_cases heq : fa = fw
            · have hsub : (⟨fa, by
                  show φ fa.1 = φ (r' i).1 ∨ φ fa.1 = φ (r' (i + 1)).1
                  dsimp only [fa]; rw [hf_col]; have ha2 : φ a.1 = i ∨ φ a.1 = i + 1 := a.2
                  simpa only [r', hroot] using ha2⟩ :
                  {z : V' // φ z.1 = φ (r' i).1 ∨ φ z.1 = φ (r' (i + 1)).1}) =
                  ⟨fw, by
                    show φ fw.1 = φ (r' i).1 ∨ φ fw.1 = φ (r' (i + 1)).1
                    dsimp only [fw]; rw [hf_col]; have hw2 : φ w.1 = i ∨ φ w.1 = i + 1 := w.2
                    simpa only [r', hroot] using hw2⟩ := Subtype.ext heq
              exact hsub ▸ ihq (fun z hz => hq z (List.mem_cons_of_mem _ hz))
            · have hadj' : F'.Adj fa fw := ⟨heq, ⟨a.1, _⟩, ⟨w.1, _⟩, rfl, rfl, induce_adj.mp edge⟩
              have hadj_ind : (F'.induce {z : V' | φ z.1 = φ (r' i).1 ∨ φ z.1 = φ (r' (i + 1)).1}).Adj
                  ⟨fa, by
                    show φ fa.1 = φ (r' i).1 ∨ φ fa.1 = φ (r' (i + 1)).1
                    dsimp only [fa]; rw [hf_col]; have ha2 : φ a.1 = i ∨ φ a.1 = i + 1 := a.2
                    simpa only [r', hroot] using ha2⟩
                  ⟨fw, by
                    show φ fw.1 = φ (r' i).1 ∨ φ fw.1 = φ (r' (i + 1)).1
                    dsimp only [fw]; rw [hf_col]; have hw2 : φ w.1 = i ∨ φ w.1 = i + 1 := w.2
                    simpa only [r', hroot] using hw2⟩ :=
                induce_adj.mpr hadj'
              exact hadj_ind.reachable.trans (ihq (fun z hz => hq z (List.mem_cons_of_mem _ hz)))
        have hf_r : ∀ j : Fin 4, f ⟨r j, (hv_nr j).symm⟩ = r' j := by
          intro j; dsimp only [f, r']; rw [dif_neg (hdrop_nr j).symm]
        by_cases hik : i = k
        · subst hik
          have h1 := hlift_walk wp1 (fun z hz hzv => hwp1 z hz (Subtype.ext hzv))
          have h2 := hlift_walk wp2 (fun z hz hzv => hwp2 z hz (Subtype.ext hzv))
          have h1' : (F'.induce {z : V' | φ z.1 = φ (r' i).1 ∨ φ z.1 = φ (r' (i + 1)).1}).Reachable
              ⟨r' i, Or.inl rfl⟩ ⟨keepV', by
                show φ keepV'.1 = φ (r' i).1 ∨ φ keepV'.1 = φ (r' (i + 1)).1
                rw [← hf_p0, hf_col]; have hp2 : φ p0.1 = i ∨ φ p0.1 = i + 1 := p0.2
                simpa only [r', hroot] using hp2⟩ := by
            convert h1 using 1
            · exact (Subtype.ext (hf_r i)).symm
            · exact (Subtype.ext hf_p0).symm
          have h2' : (F'.induce {z : V' | φ z.1 = φ (r' i).1 ∨ φ z.1 = φ (r' (i + 1)).1}).Reachable
              ⟨keepV', by
                show φ keepV'.1 = φ (r' i).1 ∨ φ keepV'.1 = φ (r' (i + 1)).1
                rw [← hf_p0, hf_col]; have hp2 : φ p0.1 = i ∨ φ p0.1 = i + 1 := p0.2
                simpa only [r', hroot] using hp2⟩ ⟨r' (i + 1), Or.inr rfl⟩ := by
            convert h2 using 1
            · exact (Subtype.ext hf_q0).symm
            · exact (Subtype.ext (hf_r (i + 1))).symm
          exact h1'.trans h2'
        · have havoid : ∀ z ∈ (P i).support, z.1 ≠ v := fun z hz hzv =>
            hv_only i hik ⟨hzv ▸ z.2, hzv ▸ hz⟩
          have hr := hlift_walk (P i) havoid
          show (F'.induce {z : V' | φ z.1 = φ (r' i).1 ∨ φ z.1 = φ (r' (i + 1)).1}).Reachable
            ⟨r' i, Or.inl rfl⟩ ⟨r' (i + 1), Or.inr rfl⟩
          convert hr using 1
          · exact (Subtype.ext (hf_r i)).symm
          · exact (Subtype.ext (hf_r (i + 1))).symm
      obtain ⟨B', hB'r, hB'd, hB'c, hB'a⟩ := ih (Fintype.card V') hcard' V' F' (fun z => φ z.1) r' rfl
        hprop' (fun i => hroot i) hkempe'
      -- Lift B' back to F by expanding keepV' ↦ {keep, v, drop}!
      let tri : Set V := {keep, v, drop}
      have htri_conn : (F.induce tri).Connected := by
        refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨v, Or.inr (Or.inl rfl)⟩, ?_⟩
        rintro ⟨w, hw⟩
        rcases hw with rfl | rfl | rfl
        · exact Adj.reachable (induce_adj.mpr hkeep_adj_v.symm)
        · exact Reachable.refl _
        · exact Adj.reachable (induce_adj.mpr hdrop_adj_v.symm)
      let liftSet : Set V' → Set V := fun S' =>
        (Subtype.val '' (S' \ {keepV'})) ∪ (if keepV' ∈ S' then tri else ∅)
      have hmem_lift : ∀ {S' : Set V'} {a : {z : V // z ≠ v}}, f a ∈ S' → a.1 ∈ liftSet S' := by
        intro S' a ha
        dsimp only [liftSet]
        by_cases had : a.1 = drop
        · right
          have hfa : f a = keepV' := dif_pos had
          rw [hfa] at ha; rw [if_pos ha]; exact Or.inr (Or.inr had)
        · have hfa : f a = ⟨a.1, a.2, had⟩ := dif_neg had
          rw [hfa] at ha
          by_cases hak : a.1 = keep
          · right
            have hkeq : (⟨a.1, a.2, had⟩ : V') = keepV' := Subtype.ext hak
            rw [hkeq] at ha; rw [if_pos ha]; exact Or.inl hak
          · left
            exact ⟨⟨a.1, a.2, had⟩, ⟨ha, fun h => hak (congrArg Subtype.val h)⟩, rfl⟩
      refine ⟨fun i => liftSet (B' i), ?_, ?_, ?_, ?_⟩
      · intro i
        have hf_ri : f ⟨r i, (hv_nr i).symm⟩ = r' i := by
          dsimp only [f, r']; rw [dif_neg (hdrop_nr i).symm]
        exact hmem_lift (hf_ri.symm ▸ hB'r i)
      · intro i j hij
        have hd := hB'd i j hij
        refine Set.disjoint_left.mpr ?_
        intro w hwi hwj
        rcases hwi with ⟨u1, ⟨hu1, hu1ne⟩, rfl⟩ | ht1
        · rcases hwj with ⟨u2, ⟨hu2, _⟩, hu12⟩ | ht2
          · exact Set.disjoint_left.mp hd hu1 (Subtype.ext hu12 ▸ hu2)
          · split_ifs at ht2 with hkj
            · rcases ht2 with h1 | h2 | h3
              · exact hu1ne (Subtype.ext h1)
              · exact u1.2.1 h2
              · exact u1.2.2 h3
            · exact ht2
        · split_ifs at ht1 with hki
          · rcases hwj with ⟨u2, ⟨_, hu2ne⟩, hu2eq⟩ | ht2
            · rcases ht1 with h1 | h2 | h3
              · exact hu2ne (Subtype.ext (hu2eq.trans h1))
              · exact u2.2.1 (hu2eq.trans h2)
              · exact u2.2.2 (hu2eq.trans h3)
            · split_ifs at ht2 with hkj
              · exact Set.disjoint_left.mp hd hki hkj
              · exact ht2
          · exact ht1
      · intro i
        let S' := B' i
        have hc := hB'c i
        let br' : S' → Set V := fun u => if u.1 = keepV' then tri else {u.1.1}
        have hbr'_conn : ∀ u : S', (F.induce (br' u)).Connected := fun u => by
          by_cases hu : u.1 = keepV'
          · have hbu : br' u = tri := if_pos hu
            rw [hbu]; exact htri_conn
          · have hbu : br' u = {u.1.1} := if_neg hu
            rw [hbu]; exact OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.singleton_conn F u.1.1
        have hbr'_edge : ∀ ⦃u w : S'⦄, (F'.induce S').Adj u w →
            ∃ a ∈ br' u, ∃ b ∈ br' w, F.Adj a b := by
          intro u w huw
          obtain ⟨_, a, b, ha, hb, eab⟩ := induce_adj.mp huw
          refine ⟨a.1, ?_, b.1, ?_, eab⟩
          · dsimp only [br']; split_ifs with hu
            · rw [hu] at ha; dsimp only [f] at ha
              split_ifs at ha with had
              · exact Or.inr (Or.inr had)
              · exact Or.inl (congrArg Subtype.val ha)
            · dsimp only [f] at ha
              split_ifs at ha with had
              · exact (hu ha.symm).elim
              · exact congrArg Subtype.val ha
          · dsimp only [br']; split_ifs with hw
            · rw [hw] at hb; dsimp only [f] at hb
              split_ifs at hb with hbd
              · exact Or.inr (Or.inr hbd)
              · exact Or.inl (congrArg Subtype.val hb)
            · dsimp only [f] at hb
              split_ifs at hb with hbd
              · exact (hw hb.symm).elim
              · exact congrArg Subtype.val hb
        have heq_set : {w : V | ∃ u : S', u ∈ (Set.univ : Set S') ∧ w ∈ br' u} = liftSet S' := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, liftSet, Set.mem_union,
            Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨u, hu⟩, hw⟩
            dsimp only [br'] at hw
            split_ifs at hw with huk
            · right; rw [if_pos (huk ▸ hu)]; exact hw
            · left; exact ⟨u, ⟨hu, huk⟩, hw.symm⟩
          · rintro (⟨u, ⟨hu, huk⟩, rfl⟩ | ht)
            · exact ⟨⟨u, hu⟩, by dsimp only [br']; rw [if_neg huk]; rfl⟩
            · split_ifs at ht with hkS
              · exact ⟨⟨keepV', hkS⟩, by dsimp only [br']; rw [if_pos rfl]; exact ht⟩
              · exact ht.elim
        have huniv_conn : ((F'.induce S').induce (Set.univ : Set S')).Connected := by
          let equiv : (F'.induce S').induce (Set.univ : Set S') ≃g F'.induce S' :=
            { toFun := Subtype.val, invFun := fun u => ⟨u, trivial⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
          exact equiv.connected_iff.mpr hc
        have hjoin := OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.join_connected
          br' hbr'_conn hbr'_edge Set.univ huniv_conn
        rwa [heq_set] at hjoin
      · intro i
        obtain ⟨u, hu, w, hw, ⟨_, a, b, ha, hb, eab⟩⟩ := hB'a i
        exact ⟨a.1, hmem_lift (ha.symm ▸ hu), b.1, hmem_lift (hb.symm ▸ hw), eab⟩
    -- Case 3: Every nonroot v of color c lies on BOTH P (c - 1) and P c!
    push Not at hsingle
    have hall_on : ∀ (i : Fin 4) (v : V), φ v = i ∨ φ v = i + 1 → onPath i v := by
      intro i v hv
      by_cases hrt : ∃ j : Fin 4, v = r j
      · obtain ⟨j, rfl⟩ := hrt
        rw [hroot] at hv
        rcases hv with rfl | rfl
        · exact ⟨Or.inl (hroot j), (P j).start_mem_support⟩
        · exact ⟨Or.inr (hroot (i + 1)), (P i).end_mem_support⟩
      · push Not at hrt
        rcases hv with h1 | h2
        · have := (hsingle v hrt).2; rwa [h1] at this
        · have := (hsingle v hrt).1
          have hsub : φ v - 1 = i := by rw [h2]; abel
          rwa [hsub] at this
    -- Subcase 3a: All four pairs r i, r (i + 1) are already adjacent in F!
    by_cases hadj_all : ∀ i : Fin 4, F.Adj (r i) (r (i + 1))
    · refine ⟨fun i => {r i}, fun i => rfl, ?_, fun i =>
        OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.singleton_conn F (r i),
        fun i => ⟨r i, rfl, r (i + 1), rfl, hadj_all i⟩⟩
      intro i j hij
      exact Set.disjoint_singleton.mpr fun h => hij (by rw [← hroot i, ← hroot j, h])
    -- Subcase 3b: Some P i0 has a nonroot, so every color class has ≥ 2 vertices -> cyclic shift!
    push Not at hadj_all
    obtain ⟨i0, hi0_nadj⟩ := hadj_all
    -- Count of color i vertices equals length of (P i).support filtered by color i
    let colCount (i : Fin 4) : ℕ := (Finset.univ.filter fun v : V => φ v = i).card
    have hcount_eq : ∀ i : Fin 4, colCount i = colCount (i + 1) := by
      intro i
      have hfilt : ∀ c : Fin 4, (c = i ∨ c = i + 1) →
          ((P i).support.filter (fun z => decide (φ z.1 = c))).length = colCount c := by
        intro c hc
        have hnd : ((P i).support.filter (fun z => decide (φ z.1 = c))).Nodup :=
          (hP i).support_nodup.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        dsimp only [colCount]
        refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
        · intro z hz
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩
        · intro z1 _ z2 _ heq; exact Subtype.ext heq
        · intro v hv
          have hvc : φ v = c := (Finset.mem_filter.mp hv).2
          have hv_col : φ v = i ∨ φ v = i + 1 := by rcases hc with rfl | rfl <;> simp [hvc]
          obtain ⟨hmem_col, hmem_sup⟩ := hall_on i v hv_col
          refine ⟨⟨v, hmem_col⟩, ?_, rfl⟩
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨hmem_sup, hvc⟩
      have hne : i ≠ i + 1 := by fin_cases i <;> decide
      have heq_len := alternating_path_card_eq hprop hne (P i) (hroot i) (hroot (i + 1))
      rw [hfilt i (Or.inl rfl), hfilt (i + 1) (Or.inr rfl)] at heq_len
      exact heq_len
    have hcount_all : ∀ i j : Fin 4, colCount i = colCount j := by
      have h01 : colCount 0 = colCount 1 := hcount_eq 0
      have h12 : colCount 1 = colCount 2 := hcount_eq 1
      have h23 : colCount 2 = colCount 3 := hcount_eq 2
      have h02 : colCount 0 = colCount 2 := h01.trans h12
      have h03 : colCount 0 = colCount 3 := h02.trans h23
      have h0 : ∀ k : Fin 4, colCount k = colCount 0 := fun k => by
        fin_cases k
        · rfl
        · exact h01.symm
        · exact h02.symm
        · exact h03.symm
      exact fun i j => (h0 i).trans (h0 j).symm
    -- Since ¬ F.Adj (r i0) (r (i0 + 1)), P i0 has at least 3 vertices, so some color class has ≥ 2 vertices!
    have hge2 : ∀ i : Fin 4, 2 ≤ colCount i := by
      have hne_step : ∀ {a b : {x : V // φ x = i0 ∨ φ x = i0 + 1}}
          (p : (F.induce {x : V | φ x = i0 ∨ φ x = i0 + 1}).Walk a b),
          p.IsPath → a.1 ≠ b.1 → ¬ F.Adj a.1 b.1 → ∃ w ∈ p.support, w.1 ≠ a.1 ∧ w.1 ≠ b.1 := by
        intro a b p hp hab hnadj
        cases p with
        | nil => exact (hab rfl).elim
        | @cons _ w _ e q =>
          cases q with
          | nil => exact (hnadj (induce_adj.mp e)).elim
          | @cons _ _ _ e2 q2 =>
            have hnd := hp.of_cons.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact ⟨w, List.mem_cons_of_mem _ (List.mem_cons_self ..),
              (induce_adj.mp e).ne.symm, fun h => hnd.1 (Subtype.ext h ▸ q2.end_mem_support)⟩
      have hri_ne : r i0 ≠ r (i0 + 1) := fun h => by
        have h1 : i0 = i0 + 1 := (hroot i0).symm.trans ((congrArg φ h).trans (hroot (i0 + 1)))
        fin_cases i0 <;> simp at h1
      obtain ⟨w, _, hwa, hwb⟩ := hne_step (P i0) (hP i0) hri_ne hi0_nadj
      have h2w : 2 ≤ colCount (φ w.1) := by
        have hne_rw : w.1 ≠ r (φ w.1) := by
          rcases w.2 with h1 | h2
          · rw [h1]; exact hwa
          · rw [h2]; exact hwb
        have hsub : ({w.1, r (φ w.1)} : Finset V) ⊆ Finset.univ.filter (fun z => φ z = φ w.1) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hz with rfl | rfl
          · rfl
          · exact hroot _
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hne_rw] at hle
        exact hle
      intro i; rw [hcount_all i (φ w.1)]; exact h2w
    -- For each i : Fin 4, extract the neighbor y (i + 1) of r i on P i; it is a nonroot of color i + 1!
    have hex_y : ∀ i : Fin 4, ∃ y : V, φ y = i + 1 ∧ (∀ j, y ≠ r j) ∧ F.Adj (r i) y := by
      intro i
      have hstep : ∀ {a b : {x : V // φ x = i ∨ φ x = i + 1}}
          (p : (F.induce {x : V | φ x = i ∨ φ x = i + 1}).Walk a b),
          p.IsPath → φ a.1 = i → φ b.1 = i + 1 →
          (∀ v : V, φ v = i ∨ φ v = i + 1 → ∃ h, (⟨v, h⟩ : {x : V // φ x = i ∨ φ x = i + 1}) ∈ p.support) →
          ∃ y : V, φ y = i + 1 ∧ y ≠ b.1 ∧ F.Adj a.1 y := by
        intro a b p hp ha hb hall
        cases p with
        | nil =>
          have : i = i + 1 := ha.symm.trans hb
          fin_cases i <;> simp at this
        | @cons _ w _ e q =>
          have hwc : φ w.1 = i + 1 := by
            have hne := hprop a.1 w.1 (induce_adj.mp e)
            rcases w.2 with h1 | h2
            · exact (hne (ha.trans h1.symm)).elim
            · exact h2
          have hwb : w.1 ≠ b.1 := by
            intro heq
            have hqsup : q.support = [w] := by
              cases q with
              | nil => rfl
              | @cons _ _ _ _ q2 =>
                have hnd := hp.of_cons.support_nodup
                simp only [Walk.support_cons, List.nodup_cons] at hnd
                have hwb' : w = b := Subtype.ext heq
                exact (hnd.1 (hwb' ▸ q2.end_mem_support)).elim
            -- Then p only has 2 vertices {a, b}, contradicting colCount i ≥ 2!
            have h2 := hge2 i
            have hle1 : colCount i ≤ 1 := by
              have hsub : Finset.univ.filter (fun z : V => φ z = i) ⊆ {a.1} := by
                intro z hz
                have hzc : φ z = i := (Finset.mem_filter.mp hz).2
                obtain ⟨hcol, hmem⟩ := hall z (Or.inl hzc)
                simp only [Walk.support_cons, hqsup, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with hza | hzw
                · exact Finset.mem_singleton.mpr (congrArg Subtype.val hza)
                · have hzw' : z = w.1 := congrArg Subtype.val hzw
                  have : i = i + 1 := hzc.symm.trans (hzw'.symm ▸ hwc)
                  fin_cases i <;> simp at this
              exact (Finset.card_le_card hsub).trans (by simp)
            omega
          exact ⟨w.1, hwc, hwb, induce_adj.mp e⟩
      obtain ⟨y, hyc, hyne, hadj⟩ := hstep (P i) (hP i) (hroot i) (hroot (i + 1)) (hall_on i)
      refine ⟨y, hyc, fun j hj => ?_, hadj⟩
      have hjeq : j = i + 1 := by rw [← hroot j, ← hj, hyc]
      exact hyne (hjeq ▸ hj)
    choose y hy_col hy_nr hy_adj using hex_y
    -- Shift indexing: new root of color i is y (i - 1)!
    let r_new : Fin 4 → V := fun i => y (i - 1)
    have hr_new_col : ∀ i, φ (r_new i) = i := fun i => by
      dsimp only [r_new]; rw [hy_col (i - 1)]; abel
    have hr_new_nr : ∀ i j, r_new i ≠ r j := fun i j => hy_nr (i - 1) j
    -- Delete the 4 old roots {r 0, r 1, r 2, r 3}!
    let V' := {z : V // ∀ j : Fin 4, z ≠ r j}
    let F' := F.induce {z : V | ∀ j : Fin 4, z ≠ r j}
    have hcard' : Fintype.card V' < n := by
      rw [← hcard]
      exact Fintype.card_subtype_lt (p := fun z => ∀ j : Fin 4, z ≠ r j) (x := r 0) (fun h => h 0 rfl)
    let r' : Fin 4 → V' := fun i => ⟨r_new i, hr_new_nr i⟩
    have hkempe' : ∀ i : Fin 4, HasKempePath F' (fun z => φ z.1) (r' i) (r' (i + 1)) := by
      intro i
      obtain ⟨ha_col, ha_mem⟩ := hall_on i (r_new i) (Or.inl (hr_new_col i))
      obtain ⟨hb_col, hb_mem⟩ := hall_on i (r_new (i + 1)) (Or.inr (hr_new_col (i + 1)))
      have hreach := path_interior_reachable (P i) (hP i)
        ha_mem (fun h => hr_new_nr i i (congrArg Subtype.val h))
        (fun h => hr_new_nr i (i + 1) (congrArg Subtype.val h))
        hb_mem (fun h => hr_new_nr (i + 1) i (congrArg Subtype.val h))
        (fun h => hr_new_nr (i + 1) (i + 1) (congrArg Subtype.val h))
      -- Map interior of P i into F'.induce {z | φ z = i ∨ φ z = i + 1}
      have hnr_int : ∀ z : {x : V // φ x = i ∨ φ x = i + 1},
          z ≠ ⟨r i, Or.inl (hroot i)⟩ → z ≠ ⟨r (i + 1), Or.inr (hroot (i + 1))⟩ →
          ∀ j : Fin 4, z.1 ≠ r j := by
        intro z h1 h2 j hj
        rcases z.2 with hc1 | hc2
        · have : j = i := by rw [← hroot j, ← hj, hc1]
          exact h1 (Subtype.ext (this ▸ hj))
        · have : j = i + 1 := by rw [← hroot j, ← hj, hc2]
          exact h2 (Subtype.ext (this ▸ hj))
      let inc : (F.induce {x : V | φ x = i ∨ φ x = i + 1}).induce
            {z | z ∈ (P i).support ∧ z ≠ ⟨r i, Or.inl (hroot i)⟩ ∧ z ≠ ⟨r (i + 1), Or.inr (hroot (i + 1))⟩} →g
            F'.induce {z : V' | φ z.1 = φ (r' i).1 ∨ φ z.1 = φ (r' (i + 1)).1} :=
        ⟨fun z => ⟨⟨z.1.1, hnr_int z.1 z.2.2.1 z.2.2.2⟩, by
            show φ z.1.1 = φ (r' i).1 ∨ φ z.1.1 = φ (r' (i + 1)).1
            have hz2 : φ z.1.1 = i ∨ φ z.1.1 = i + 1 := z.1.2
            simpa only [r', hr_new_col] using hz2⟩,
          fun {_ _} e => e⟩
      exact hreach.map inc
    obtain ⟨B', hB'r, hB'd, hB'c, hB'a⟩ := ih (Fintype.card V') hcard' V' F' (fun z => φ z.1) r' rfl
      (fun u w e => hprop u.1 w.1 e) hr_new_col hkempe'
    -- Cyclic shift: B i := insert (r i) (Subtype.val '' B' (i + 1))!
    let B : Fin 4 → Set V := fun i => insert (r i) (Subtype.val '' B' (i + 1))
    refine ⟨B, fun i => Or.inl rfl, ?_, ?_, ?_⟩
    · intro i j hij
      refine Set.disjoint_left.mpr ?_
      rintro w (rfl | ⟨u1, hu1, rfl⟩) (hwr | ⟨u2, hu2, hu12⟩)
      · exact hij (by rw [← hroot i, ← hroot j, hwr])
      · exact u2.2 i hu12
      · exact u1.2 j hwr
      · have hne : i + 1 ≠ j + 1 := fun h => hij (add_right_cancel h)
        exact Set.disjoint_left.mp (hB'd _ _ hne) hu1 (Subtype.ext hu12 ▸ hu2)
    · intro i
      have hry_mem : r' (i + 1) ∈ B' (i + 1) := hB'r (i + 1)
      have hry_adj : F.Adj (r i) (r' (i + 1)).1 := by
        dsimp only [r', r_new]; have : i + 1 - 1 = i := by abel
        rw [this]; exact hy_adj i
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨r i, Or.inl rfl⟩, ?_⟩
      rintro ⟨w, hw⟩
      rcases hw with rfl | ⟨u, hu, rfl⟩
      · exact Reachable.refl _
      · let inc : F'.induce (B' (i + 1)) →g F.induce (B i) :=
          ⟨fun z => ⟨z.1.1, Or.inr ⟨z.1, z.2, rfl⟩⟩, fun {_ _} e => e⟩
        have hstep : (F.induce (B i)).Adj ⟨r i, Or.inl rfl⟩
            ⟨(r' (i + 1)).1, Or.inr ⟨r' (i + 1), hry_mem, rfl⟩⟩ := hry_adj
        exact hstep.reachable.trans (((hB'c (i + 1)).preconnected ⟨r' (i + 1), hry_mem⟩ ⟨u, hu⟩).map inc)
    · intro i
      obtain ⟨x, hx, z, hz, e⟩ := hB'a (i + 1)
      exact ⟨x.1, Or.inr ⟨x, hx, rfl⟩, z.1, Or.inr ⟨z, hz, rfl⟩, e⟩

-- Routing any graph on Fin 1, Fin 2, Fin 3 (triangle-free), or Fin 4 (triangle-free)!
private lemma route_fin1 {V : Type} [Fintype V] (F : SimpleGraph V) (_φ : V → Fin 1)
    (r : Fin 1 → V) (D : SimpleGraph (Fin 1)) : HasRootedModel F r D :=
  ⟨fun i => {r i}, fun _ => rfl, fun i j hij => (hij (Subsingleton.elim i j)).elim,
    fun i => OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.singleton_conn F (r i),
    fun i j hij => (D.loopless.irrefl i (Subsingleton.elim j i ▸ hij)).elim⟩

private lemma route_fin2 {V : Type} [Fintype V] (F : SimpleGraph V) (φ : V → Fin 2)
    (r : Fin 2 → V) (D : SimpleGraph (Fin 2))
    (htf : ∀ i j k, D.Adj i j → D.Adj j k → ¬ D.Adj i k)
    (hprop : ∀ u v, F.Adj u v → φ u ≠ φ v)
    (hroot : ∀ i, φ (r i) = i)
    (hkempe : ∀ i j, D.Adj i j → HasKempePath F φ (r i) (r j)) :
    HasRootedModel F r D := by
  by_cases h01 : D.Adj 0 1
  · exact route_pendant (fun _ _ F' φ' r' D' _ _ _ _ => route_fin1 F' φ' r' D')
      F φ r D htf hprop hroot hkempe 0 1 h01 (fun z hz => by fin_cases z; exact (D.loopless.irrefl 0 hz).elim; rfl)
  · exact route_isolated (fun _ _ F' φ' r' D' _ _ _ _ => route_fin1 F' φ' r' D')
      F φ r D htf hprop hroot hkempe 0 (fun y hy => by fin_cases y; exact D.loopless.irrefl 0 hy; exact h01 hy)

private lemma route_trianglefree_fin3 {V : Type} [Fintype V] (F : SimpleGraph V) (φ : V → Fin 3)
    (r : Fin 3 → V) (D : SimpleGraph (Fin 3))
    (htf : ∀ i j k, D.Adj i j → D.Adj j k → ¬ D.Adj i k)
    (hprop : ∀ u v, F.Adj u v → φ u ≠ φ v)
    (hroot : ∀ i, φ (r i) = i)
    (hkempe : ∀ i j, D.Adj i j → HasKempePath F φ (r i) (r j)) :
    HasRootedModel F r D := by
  -- Any triangle-free graph on 3 vertices has a vertex of degree ≤ 1!
  have hdeg : ∃ x : Fin 3, (∀ y, ¬ D.Adj x y) ∨ ∃ y, D.Adj x y ∧ ∀ z, D.Adj x z → z = y := by
    by_cases h01 : D.Adj 0 1 <;> by_cases h02 : D.Adj 0 2 <;> by_cases h12 : D.Adj 1 2
    · exact (htf 0 1 2 h01 h12 h02).elim
    · exact ⟨1, Or.inr ⟨0, h01.symm, fun z hz => by
        fin_cases z
        · rfl
        · exact (D.loopless.irrefl 1 hz).elim
        · exact (h12 hz).elim⟩⟩
    · exact ⟨0, Or.inr ⟨1, h01, fun z hz => by
        fin_cases z
        · exact (D.loopless.irrefl 0 hz).elim
        · rfl
        · exact (h02 hz).elim⟩⟩
    · exact ⟨0, Or.inr ⟨1, h01, fun z hz => by
        fin_cases z
        · exact (D.loopless.irrefl 0 hz).elim
        · rfl
        · exact (h02 hz).elim⟩⟩
    · exact ⟨0, Or.inr ⟨2, h02, fun z hz => by
        fin_cases z
        · exact (D.loopless.irrefl 0 hz).elim
        · exact (h01 hz).elim
        · rfl⟩⟩
    · exact ⟨0, Or.inr ⟨2, h02, fun z hz => by
        fin_cases z
        · exact (D.loopless.irrefl 0 hz).elim
        · exact (h01 hz).elim
        · rfl⟩⟩
    · exact ⟨0, Or.inl fun y hy => by
        fin_cases y
        · exact D.loopless.irrefl 0 hy
        · exact h01 hy
        · exact h02 hy⟩
    · exact ⟨0, Or.inl fun y hy => by
        fin_cases y
        · exact D.loopless.irrefl 0 hy
        · exact h01 hy
        · exact h02 hy⟩
  obtain ⟨x, hx0 | ⟨y, hxy, huniq⟩⟩ := hdeg
  · exact route_isolated (fun _ _ => route_fin2) F φ r D htf hprop hroot hkempe x hx0
  · exact route_pendant (fun _ _ => route_fin2) F φ r D htf hprop hroot hkempe x y hxy huniq

-- MAIN ROUTING THEOREM: Every triangle-free graph D on Fin 4 has a rooted D-minor in 4 colors!
private lemma route_trianglefree_fin4 {V : Type} [Fintype V] (F : SimpleGraph V) (φ : V → Fin 4)
    (r : Fin 4 → V) (D : SimpleGraph (Fin 4))
    (htf : ∀ i j k, D.Adj i j → D.Adj j k → ¬ D.Adj i k)
    (hprop : ∀ u v, F.Adj u v → φ u ≠ φ v)
    (hroot : ∀ i, φ (r i) = i)
    (hkempe : ∀ i j, D.Adj i j → HasKempePath F φ (r i) (r j)) :
    HasRootedModel F r D := by
  by_cases hleaf : ∃ x : Fin 4, (∀ y, ¬ D.Adj x y) ∨ ∃ y, D.Adj x y ∧ ∀ z, D.Adj x z → z = y
  · obtain ⟨x, hx0 | ⟨y, hxy, huniq⟩⟩ := hleaf
    · exact route_isolated (fun _ _ => route_trianglefree_fin3) F φ r D htf hprop hroot hkempe x hx0
    · exact route_pendant (fun _ _ => route_trianglefree_fin3) F φ r D htf hprop hroot hkempe x y hxy huniq
  · -- Every vertex has degree ≥ 2 in triangle-free D on Fin 4 => D is isomorphic to C_4!
    have hdeg2 : ∀ x : Fin 4, ∃ y z : Fin 4, y ≠ z ∧ D.Adj x y ∧ D.Adj x z := by
      intro x
      by_contra h
      push Not at h
      apply hleaf
      by_cases hex : ∃ y, D.Adj x y
      · obtain ⟨y, hxy⟩ := hex
        exact ⟨x, Or.inr ⟨y, hxy, fun z hxz => by_contra fun hzy => h y z (Ne.symm hzy) hxy hxz⟩⟩
      · push Not at hex
        exact ⟨x, Or.inl hex⟩
    -- Build σ : Equiv.Perm (Fin 4) such that D.Adj (σ i) (σ j) ↔ (j = i + 1 ∨ i = j + 1)
    obtain ⟨a, b, hab, h0a, h0b⟩ := hdeg2 0
    have ha0 : a ≠ 0 := h0a.ne.symm
    have hb0 : b ≠ 0 := h0b.ne.symm
    have hnab : ¬ D.Adj a b := fun h => htf 0 a b h0a h h0b
    obtain ⟨c, hc0, hca, hcb⟩ : ∃ c : Fin 4, c ≠ 0 ∧ c ≠ a ∧ c ≠ b := by
      fin_cases a <;> fin_cases b <;>
        (first | exact (hab rfl).elim | exact (ha0 rfl).elim | exact (hb0 rfl).elim |
          exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩)
    have hfour : ∀ w : Fin 4, w = 0 ∨ w = a ∨ w = b ∨ w = c := by
      have hcard4 : ({0, a, b, c} : Finset (Fin 4)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [ha0.symm, hb0.symm, hc0.symm]),
            Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
            Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton]
      have huniv : ({0, a, b, c} : Finset (Fin 4)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simp [hcard4])
      intro w
      have hw : w ∈ ({0, a, b, c} : Finset (Fin 4)) := huniv.symm ▸ Finset.mem_univ w
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
    have hac : D.Adj a c := by
      obtain ⟨y, z, hyz, hay, haz⟩ := hdeg2 a
      have hcases : ∀ w : Fin 4, D.Adj a w → w = 0 ∨ w = c := by
        intro w haw
        have hwa : w ≠ a := haw.ne.symm
        have hwb : w ≠ b := fun h => hnab (h ▸ haw)
        rcases hfour w with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hwa rfl).elim
        · exact (hwb rfl).elim
        · exact Or.inr rfl
      rcases hcases y hay with rfl | rfl <;> rcases hcases z haz with rfl | rfl
      · exact (hyz rfl).elim
      · exact haz
      · exact hay
      · exact (hyz rfl).elim
    have hbc : D.Adj b c := by
      obtain ⟨y, z, hyz, hby, hbz⟩ := hdeg2 b
      have hcases : ∀ w : Fin 4, D.Adj b w → w = 0 ∨ w = c := by
        intro w hbw
        have hwb : w ≠ b := hbw.ne.symm
        have hwa : w ≠ a := fun h => hnab (h ▸ hbw).symm
        rcases hfour w with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hwa rfl).elim
        · exact (hwb rfl).elim
        · exact Or.inr rfl
      rcases hcases y hby with rfl | rfl <;> rcases hcases z hbz with rfl | rfl
      · exact (hyz rfl).elim
      · exact hbz
      · exact hby
      · exact (hyz rfl).elim
    have hn0c : ¬ D.Adj 0 c := fun h => htf 0 a c h0a hac h
    let fσ : Fin 4 → Fin 4 := fun i => match i.1 with | 0 => 0 | 1 => a | 2 => c | _ => b
    have hfσ_inj : Function.Injective fσ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [fσ]
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective fσ (Finite.injective_iff_bijective.mp hfσ_inj)
    have hσ_cyc : ∀ i : Fin 4, D.Adj (σ i) (σ (i + 1)) := by
      intro i
      fin_cases i <;> simpa [σ, fσ] using (by first | exact h0a | exact hac | exact hbc.symm | exact h0b.symm)
    have hσ_only : ∀ i j : Fin 4, D.Adj (σ i) (σ j) → j = i + 1 ∨ i = j + 1 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [σ, Equiv.ofBijective_apply, fσ] at hij <;>
        first | exact Or.inl rfl | exact Or.inr rfl |
          exact (D.loopless.irrefl _ hij).elim |
          exact (hn0c hij).elim | exact (hn0c hij.symm).elim |
          exact (hnab hij).elim | exact (hnab hij.symm).elim
    -- Route the 4-cycle on σ-permuted colors and roots!
    let φ' : V → Fin 4 := fun v => σ.symm (φ v)
    let r' : Fin 4 → V := fun i => r (σ i)
    have hprop' : ∀ u v, F.Adj u v → φ' u ≠ φ' v := fun u v e h => hprop u v e (σ.symm.injective h)
    have hroot' : ∀ i, φ' (r' i) = i := fun i => by dsimp only [φ', r']; rw [hroot, Equiv.symm_apply_apply]
    have hkempe' : ∀ i : Fin 4, HasKempePath F φ' (r' i) (r' (i + 1)) := by
      intro i
      obtain ⟨p⟩ := hkempe (σ i) (σ (i + 1)) (hσ_cyc i)
      let inc : F.induce {x : V | φ x = φ (r (σ i)) ∨ φ x = φ (r (σ (i + 1)))} →g
                F.induce {x : V | φ' x = φ' (r' i) ∨ φ' x = φ' (r' (i + 1))} :=
        ⟨fun z => ⟨z.1, by
            dsimp only [φ', r']
            rcases z.2 with h1 | h2
            · left; exact congrArg σ.symm h1
            · right; exact congrArg σ.symm h2⟩,
          fun {_ _} e => e⟩
      exact ⟨p.map inc⟩
    obtain ⟨B', hB'r, hB'd, hB'c, hB'a⟩ :=
      route_cycle4_aux (Fintype.card V) V F φ' r' rfl hprop' hroot' hkempe'
    refine ⟨fun i => B' (σ.symm i), ?_, ?_, fun i => hB'c (σ.symm i), ?_⟩
    · intro i; simpa [r'] using hB'r (σ.symm i)
    · intro i j hij; exact hB'd _ _ (fun h => hij (σ.symm.injective h))
    · intro i j hij
      have h1 : D.Adj (σ (σ.symm i)) (σ (σ.symm j)) := by simpa using hij
      rcases hσ_only (σ.symm i) (σ.symm j) h1 with h | h
      · dsimp only; rw [h]; exact hB'a (σ.symm i)
      · dsimp only; rw [h]
        obtain ⟨x, hx, y, hy, e⟩ := hB'a (σ.symm j)
        exact ⟨y, hy, x, hx, e.symm⟩


-- ============================================================================
-- Section 3: Extremal Coloring, Component Recoloring, and the Four Cases
-- ============================================================================

-- Helper: a coloring φ on A ∪ S that is proper and monochromatic on U (with color cU),
-- maximizing (φ '' W).ncard, has every large color class on W contained in a single (a, f)-component!
private lemma extremal_kempe_connected {V : Type} [Fintype V] {G : SimpleGraph V}
    {S A U : Set V} (hU_sub : U ⊆ S)
    {φ : V → Fin 6} {cU : Fin 6}
    (hprop : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ x ≠ φ y)
    (hmono : ∀ u ∈ U, φ u = cU)
    (hmax : ∀ φ' : V → Fin 6, (∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ' x ≠ φ' y) →
      (∃ c', ∀ u ∈ U, φ' u = c') → (φ' '' (S \ U)).ncard ≤ (φ '' (S \ U)).ncard)
    {a f : Fin 6} (ha : a ≠ cU) (hf : f ∉ φ '' S)
    {w1 w2 : V} (hw1 : w1 ∈ S \ U) (hw2 : w2 ∈ S \ U) (hφ1 : φ w1 = a) (hφ2 : φ w2 = a) :
    KempeReach G (A ∪ S) φ a f w1 w2 := by
  by_contra hnr
  let K := kempeComp G (A ∪ S) φ a f w1
  let φ' : V → Fin 6 := fun v => if v ∈ K then swapColor a f (φ v) else φ v
  have hprop' : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ' x ≠ φ' y :=
    swap_on_kempeComp_proper hprop a f w1
  have hU_disj : ∀ u ∈ U, u ∉ K := fun u hu huK => by
    rcases kempeComp_color huK with h1 | h2
    · exact ha (h1.symm.trans (hmono u hu))
    · exact hf ⟨u, hU_sub hu, h2⟩
  have hmono' : ∃ c', ∀ u ∈ U, φ' u = c' :=
    ⟨cU, fun u hu => by simp only [φ', if_neg (hU_disj u hu), hmono u hu]⟩
  have hw1K : w1 ∈ K := mem_kempeComp_self (Or.inr hw1.1) (Or.inl hφ1)
  have hw2K : w2 ∉ K := hnr
  have hsub : insert f (φ '' (S \ U)) ⊆ φ' '' (S \ U) := by
    intro c hc
    rcases Set.mem_insert_iff.mp hc with rfl | ⟨w, hw, rfl⟩
    · refine ⟨w1, hw1, ?_⟩
      simp only [φ', if_pos hw1K, hφ1, swapColor_self_left]
    · by_cases hwa : φ w = a
      · refine ⟨w2, hw2, ?_⟩
        simp only [φ', if_neg hw2K, hφ2, hwa]
      · have hwK : w ∉ K := fun hwK => by
          rcases kempeComp_color hwK with h1 | h2
          · exact hwa h1
          · exact hf ⟨w, hw.1, h2⟩
        refine ⟨w, hw, ?_⟩
        simp only [φ', if_neg hwK]
  have hf_notW : f ∉ φ '' (S \ U) := fun ⟨w, hw, hc⟩ => hf ⟨w, hw.1, hc⟩
  have hle := Set.ncard_le_ncard hsub
  rw [Set.ncard_insert_of_notMem hf_notW] at hle
  have hmax' := hmax φ' hprop' hmono'
  omega

-- Helper: distinct components of G[(A ∪ S) \ X] meeting U, and simultaneous recoloring on them!
private lemma recolor_with_U_comps {V : Type} [Fintype V] {G : SimpleGraph V}
    {S A U X : Set V} (_hU_sub : U ⊆ S) (_hX_sub : X ⊆ A ∪ S) (_hUX : Disjoint U X)
    {φ₀ φX : V → Fin 6} {cU' : Fin 6}
    (hprop0 : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ₀ x ≠ φ₀ y)
    (hmono0 : ∀ u ∈ U, φ₀ u = cU')
    (hpropX : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → φX x ≠ φX y)
    (lam : {D : Set V // ∃ u ∈ U, D = compIn G ((A ∪ S) \ X) u} → Fin 6)
    (hbdry : ∀ (x : V) (_hx : x ∈ X)
      (D : {D : Set V // ∃ u ∈ U, D = compIn G ((A ∪ S) \ X) u})
      (y : V) (_hy : y ∈ D.1), G.Adj x y → φX x ≠ swapColor cU' (lam D) (φ₀ y))
    (hrest : ∀ (x : V) (_hx : x ∈ X) (y : V) (_hy : y ∈ (A ∪ S) \ X),
      (∀ u ∈ U, y ∉ compIn G ((A ∪ S) \ X) u) → G.Adj x y → φX x ≠ φ₀ y) :
    ∃ ψ : V → Fin 6,
      (∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → ψ x ≠ ψ y) ∧
      (∀ x ∈ X, ψ x = φX x) ∧
      (∀ D : {D : Set V // ∃ u ∈ U, D = compIn G ((A ∪ S) \ X) u},
        ∀ u ∈ U, u ∈ D.1 → ψ u = lam D) := by
  let Y := (A ∪ S) \ X
  let CompT := {D : Set V // ∃ u ∈ U, D = compIn G Y u}
  have hcomp_uniq : ∀ (D1 D2 : CompT) (v : V), v ∈ D1.1 → v ∈ D2.1 → D1 = D2 := by
    intro D1 D2 v hv1 hv2
    obtain ⟨u1, _, h1⟩ := D1.2
    obtain ⟨u2, _, h2⟩ := D2.2
    apply Subtype.ext
    rw [h1] at hv1 ⊢; rw [h2] at hv2 ⊢
    exact (compIn_eq_or_disjoint).resolve_right (Set.not_disjoint_iff.mpr ⟨v, hv1, hv2⟩)
  let ψ : V → Fin 6 := fun v =>
    if v ∈ X then φX v
    else if h : ∃ D : CompT, v ∈ D.1 then swapColor cU' (lam h.choose) (φ₀ v)
    else φ₀ v
  have hψ_X : ∀ v ∈ X, ψ v = φX v := fun v hv => by simp [ψ, hv]
  have hψ_D : ∀ (D : CompT) (v : V), v ∈ D.1 → ψ v = swapColor cU' (lam D) (φ₀ v) := by
    intro D v hv
    obtain ⟨u, _, hDu⟩ := D.2
    have hvY : v ∈ Y := compIn_subset (hDu ▸ hv)
    have hvX : v ∉ X := hvY.2
    have hex : ∃ D' : CompT, v ∈ D'.1 := ⟨D, hv⟩
    simp only [ψ, if_neg hvX, dif_pos hex]
    have heq : hex.choose = D := hcomp_uniq hex.choose D v hex.choose_spec hv
    rw [heq]
  have hψ_rest : ∀ v ∈ Y, (∀ u ∈ U, v ∉ compIn G Y u) → ψ v = φ₀ v := by
    intro v hv hnot
    have hex : ¬ ∃ D : CompT, v ∈ D.1 := by
      rintro ⟨⟨D, u, hu, rfl⟩, hvD⟩; exact hnot u hu hvD
    simp only [ψ, if_neg hv.2, dif_neg hex]
  refine ⟨ψ, ?_, hψ_X, ?_⟩
  · intro x hx y hy hadj
    by_cases hxX : x ∈ X <;> by_cases hyX : y ∈ X
    · rw [hψ_X x hxX, hψ_X y hyX]; exact hpropX x hxX y hyX hadj
    · have hyY : y ∈ Y := ⟨hy, hyX⟩
      by_cases hyD : ∃ D : CompT, y ∈ D.1
      · obtain ⟨D, hDy⟩ := hyD
        rw [hψ_X x hxX, hψ_D D y hDy]
        exact hbdry x hxX D y hDy hadj
      · push Not at hyD
        have hnot : ∀ u ∈ U, y ∉ compIn G Y u := fun u hu h => hyD ⟨compIn G Y u, u, hu, rfl⟩ h
        rw [hψ_X x hxX, hψ_rest y hyY hnot]
        exact hrest x hxX y hyY hnot hadj
    · have hxY : x ∈ Y := ⟨hx, hxX⟩
      by_cases hxD : ∃ D : CompT, x ∈ D.1
      · obtain ⟨D, hDx⟩ := hxD
        rw [hψ_X y hyX, hψ_D D x hDx]
        exact (hbdry y hyX D x hDx hadj.symm).symm
      · push Not at hxD
        have hnot : ∀ u ∈ U, x ∉ compIn G Y u := fun u hu h => hxD ⟨compIn G Y u, u, hu, rfl⟩ h
        rw [hψ_X y hyX, hψ_rest x hxY hnot]
        exact (hrest y hyX x hxY hnot hadj.symm).symm
    · have hxY : x ∈ Y := ⟨hx, hxX⟩
      have hyY : y ∈ Y := ⟨hy, hyX⟩
      by_cases hxD : ∃ D : CompT, x ∈ D.1
      · obtain ⟨D, hDx⟩ := hxD
        obtain ⟨u, _, hDu⟩ := D.2
        have hDy : y ∈ D.1 := hDu.symm ▸ compIn_closed_adj (hDu ▸ hDx) hyY hadj
        rw [hψ_D D x hDx, hψ_D D y hDy]
        exact fun h => hprop0 x hx y hy hadj (swapColor_injective cU' (lam D) h)
      · by_cases hyD : ∃ D : CompT, y ∈ D.1
        · obtain ⟨D, hDy⟩ := hyD
          obtain ⟨u, _, hDu⟩ := D.2
          have hDx : x ∈ D.1 := hDu.symm ▸ compIn_closed_adj (hDu ▸ hDy) hxY hadj.symm
          exact (hxD ⟨D, hDx⟩).elim
        · push Not at hxD hyD
          have hnx : ∀ u ∈ U, x ∉ compIn G Y u := fun u hu h => hxD ⟨compIn G Y u, u, hu, rfl⟩ h
          have hny : ∀ u ∈ U, y ∉ compIn G Y u := fun u hu h => hyD ⟨compIn G Y u, u, hu, rfl⟩ h
          rw [hψ_rest x hxY hnx, hψ_rest y hyY hny]
          exact hprop0 x hx y hy hadj
  · intro D u hu huD
    rw [hψ_D D u huD, hmono0 u hu, swapColor_self_left]

-- Helper: cardinality of U_comps is at most U.ncard
private lemma card_U_comps_le {V : Type} [Fintype V] {G : SimpleGraph V}
    {Y U : Set V} :
    Fintype.card {D : Set V // ∃ u ∈ U, D = compIn G Y u} ≤ U.ncard := by
  let S_img : Set (Set V) := compIn G Y '' U
  have h1 : Fintype.card {D : Set V // ∃ u ∈ U, D = compIn G Y u} = S_img.ncard := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    refine Nat.card_congr ⟨fun D => ⟨D.1, let ⟨u, hu, heq⟩ := D.2; ⟨u, hu, heq.symm⟩⟩,
      fun D => ⟨D.1, let ⟨u, hu, heq⟩ := D.2; ⟨u, hu, heq.symm⟩⟩, fun _ => rfl, fun _ => rfl⟩
  rw [h1]
  exact Set.ncard_image_le

-- Helper: picking unused colors outside a Finset of Fin 6
private lemma exists_unused_color1 (s : Finset (Fin 6)) (hs : s.card ≤ 5) :
    ∃ c : Fin 6, c ∉ s := by
  by_contra h; push Not at h
  have hle : (Finset.univ : Finset (Fin 6)).card ≤ s.card :=
    Finset.card_le_card fun c _ => h c
  simp at hle; omega

private lemma exists_unused_color2 (s : Finset (Fin 6)) (hs : s.card ≤ 4) :
    ∃ c1 c2 : Fin 6, c1 ≠ c2 ∧ c1 ∉ s ∧ c2 ∉ s := by
  obtain ⟨c1, hc1⟩ := exists_unused_color1 s (by omega)
  obtain ⟨c2, hc2⟩ := exists_unused_color1 (insert c1 s) (by rw [Finset.card_insert_of_notMem hc1]; omega)
  simp only [Finset.mem_insert, not_or] at hc2
  exact ⟨c1, c2, Ne.symm hc2.1, hc1, hc2.2⟩

-- ============================================================================
-- CASE 1: p = 1 (all of W has one color a0, |W| ≥ 2, |U| ≤ 4)
-- ============================================================================
private lemma case_p1 {V : Type} [Fintype V] {G : SimpleGraph V}
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V →
      ∀ B : W → Set V, (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i, (G.induce (B i)).Connected) →
      (∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) →
      H.Colorable 6)
    {S A B U : Set V} (hsep : Separation G S A B) (hS6 : S.ncard ≤ 6)
    (hU_sub : U ⊆ S) (hW_ge2 : 2 ≤ (S \ U).ncard)
    {φ : V → Fin 6} {cU a0 : Fin 6} (ha0_ne : a0 ≠ cU)
    (hprop : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ x ≠ φ y)
    (hmono : ∀ u ∈ U, φ u = cU)
    (hW_col : ∀ w ∈ S \ U, φ w = a0)
    (hmax : ∀ φ' : V → Fin 6, (∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ' x ≠ φ' y) →
      (∃ c', ∀ u ∈ U, φ' u = c') → (φ' '' (S \ U)).ncard ≤ (φ '' (S \ U)).ncard) :
    G.Colorable 6 := by
  have hS_split : (S \ U).ncard + U.ncard = S.ncard := Set.ncard_sdiff_add_ncard_of_subset hU_sub
  have hU_le4 : U.ncard ≤ 4 := by omega
  obtain ⟨w0, hw0⟩ : (S \ U).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  -- Pick auxiliary color f0 ∉ {cU, a0}
  obtain ⟨f0, hf0⟩ := exists_unused_color1 ({cU, a0} : Finset (Fin 6))
    (by exact (Finset.card_insert_le _ _).trans (by simp))
  have hf0_cU : f0 ≠ cU := fun h => hf0 (by simp [h])
  have hf0_a0 : f0 ≠ a0 := fun h => hf0 (by simp [h])
  have hf0_notS : f0 ∉ φ '' S := by
    rintro ⟨s, hs, hsc⟩
    by_cases hsU : s ∈ U
    · exact hf0_cU (hsc.symm.trans (hmono s hsU))
    · exact hf0_a0 (hsc.symm.trans (hW_col s ⟨hs, hsU⟩))
  -- C1 = (a0, f0)-component of w0 in G[A ∪ S]; contains all of S \ U!
  let C1 := kempeComp G (A ∪ S) φ a0 f0 w0
  have hW_sub_C1 : S \ U ⊆ C1 := fun w hw =>
    extremal_kempe_connected hU_sub hprop hmono hmax ha0_ne hf0_notS hw0 hw (hW_col w0 hw0) (hW_col w hw)
  have hC1_sub : C1 ⊆ A ∪ S := kempeComp_subset
  have hU_disj_C1 : Disjoint U C1 := Set.disjoint_left.mpr fun u hu huC => by
    rcases kempeComp_color huC with h1 | h2
    · exact ha0_ne (h1.symm.trans (hmono u hu))
    · exact hf0_cU (h2.symm.trans (hmono u hu))
  let Y := (A ∪ S) \ C1
  let CompT := {D : Set V // ∃ u ∈ U, D = compIn G Y u}
  let ι := Option CompT
  let M : ι → Set V := fun i => match i with | none => C1 | some D => D.1
  have hcard_CompT : Fintype.card CompT ≤ U.ncard := card_U_comps_le
  have hcard_ι : Fintype.card ι ≤ S.ncard := by
    dsimp only [ι]; rw [Fintype.card_option]; omega
  refine gluing_of_faithful small hsep M hcard_ι ?_ ?_ ?_ ?_ ?_
  · intro i; cases i with
    | none => exact hC1_sub
    | some D => dsimp only [M]; obtain ⟨u, _, hDu⟩ := D.2; exact hDu.symm ▸ compIn_subset.trans Set.sdiff_subset
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some D =>
        obtain ⟨u, _, hDu⟩ := D.2
        exact Set.disjoint_sdiff_right.mono_right (hDu.symm ▸ compIn_subset)
    | some D1 =>
      cases j with
      | none =>
        obtain ⟨u, _, hDu⟩ := D1.2
        exact Set.disjoint_sdiff_left.mono_left (hDu.symm ▸ compIn_subset)
      | some D2 =>
        dsimp only [M]
        obtain ⟨u1, _, h1⟩ := D1.2; obtain ⟨u2, _, h2⟩ := D2.2
        have hne : D1.1 ≠ D2.1 := fun h => hij (congrArg some (Subtype.ext h))
        rw [h1, h2] at hne ⊢
        exact (compIn_eq_or_disjoint).resolve_left hne
  · intro i; cases i with
    | none => exact kempeComp_connected (Or.inr hw0.1) (Or.inl (hW_col w0 hw0))
    | some D =>
      dsimp only [M]
      obtain ⟨u, hu, hDu⟩ := D.2
      rw [hDu]
      exact compIn_connected ⟨Or.inr (hU_sub hu), Set.disjoint_left.mp hU_disj_C1 hu⟩
  · intro s hs
    by_cases hsU : s ∈ U
    · exact ⟨some ⟨compIn G Y s, s, hsU, rfl⟩, mem_compIn_self ⟨Or.inr hs, Set.disjoint_left.mp hU_disj_C1 hsU⟩⟩
    · exact ⟨none, hW_sub_C1 ⟨hs, hsU⟩⟩
  · -- Faithfulness of M!
    intro γ hγ_prop
    -- Total colors used by γ on Option CompT is at most 1 + card CompT ≤ 5 < 6!
    let used : Finset (Fin 6) := Finset.univ.image γ
    have hused_le : used.card ≤ 5 := by
      calc used.card ≤ Fintype.card ι := Finset.card_image_le
        _ = Fintype.card CompT + 1 := Fintype.card_option
        _ ≤ 5 := by omega
    obtain ⟨cfree, hcfree⟩ := exists_unused_color1 used hused_le
    have hcfree_ne : ∀ i : ι, γ i ≠ cfree := fun i h => hcfree (h ▸ Finset.mem_image_of_mem γ (Finset.mem_univ i))
    -- Build permutation σ : Fin 6 ≃ Fin 6 mapping a0 ↦ γ none, f0 ↦ cfree!
    have hinj : Set.InjOn (fun c : Fin 6 => if c = a0 then γ none else cfree) ↑({a0, f0} : Finset (Fin 6)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · simp only [↓reduceIte, if_neg hf0_a0] at hxy; exact (hcfree_ne none hxy).elim
      · simp only [↓reduceIte, if_neg hf0_a0] at hxy; exact (hcfree_ne none hxy.symm).elim
      · rfl
    obtain ⟨σ, hσ⟩ := exists_perm_of_injOn ({a0, f0} : Finset (Fin 6))
      (fun c => if c = a0 then γ none else cfree) hinj
    have hσ_a0 : σ a0 = γ none := by simpa using hσ a0 (by simp)
    have hσ_f0 : σ f0 = cfree := by simpa [hf0_a0] using hσ f0 (by simp)
    let φ₀ : V → Fin 6 := fun v => σ (φ v)
    have hprop0 : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ₀ x ≠ φ₀ y := perm_proper hprop σ
    have hmono0 : ∀ u ∈ U, φ₀ u = σ cU := fun u hu => congrArg σ (hmono u hu)
    obtain ⟨ψ, hψ_prop, hψ_C1, hψ_U⟩ := recolor_with_U_comps hU_sub hC1_sub hU_disj_C1
      hprop0 hmono0 (fun x hx y hy e => hprop0 x (hC1_sub hx) y (hC1_sub hy) e)
      (fun D => γ (some D))
      (fun x hx D y hy hadj => by
        -- x ∈ C1, y ∈ D ∈ CompT, G.Adj x y!
        obtain ⟨u, _, hDu⟩ := D.2
        have hyY : y ∈ Y := compIn_subset (hDu ▸ hy)
        have hφy_not : φ y ≠ a0 ∧ φ y ≠ f0 := by
          constructor <;> intro h
          · exact hyY.2 (kempeComp_closed_adj hx hyY.1 hadj (Or.inl h))
          · exact hyY.2 (kempeComp_closed_adj hx hyY.1 hadj (Or.inr h))
        have hφx_in : φ₀ x = γ none ∨ φ₀ x = cfree := by
          rcases kempeComp_color hx with h1 | h2
          · left; dsimp only [φ₀]; rw [h1, hσ_a0]
          · right; dsimp only [φ₀]; rw [h2, hσ_f0]
        have hγ_ne : γ (some D) ≠ γ none :=
          (hγ_prop none (some D) (by simp) ⟨x, hx, y, hy, hadj⟩).symm
        have hγ_cfree : γ (some D) ≠ cfree := hcfree_ne (some D)
        have hφ0y_not : φ₀ y ≠ γ none ∧ φ₀ y ≠ cfree := by
          constructor <;> intro h
          · exact hφy_not.1 (σ.injective (h.trans hσ_a0.symm))
          · exact hφy_not.2 (σ.injective (h.trans hσ_f0.symm))
        intro heq
        dsimp only [swapColor] at heq
        split_ifs at heq with h1 h2
        · rcases hφx_in with hx1 | hx2
          · exact hγ_ne (heq.symm.trans hx1)
          · exact hγ_cfree (heq.symm.trans hx2)
        · rcases hφx_in with hx1 | hx2
          · exact ha0_ne (σ.injective (hσ_a0.trans (hx1.symm.trans heq)))
          · exact hf0_cU (σ.injective (hσ_f0.trans (hx2.symm.trans heq)))
        · rcases hφx_in with hx1 | hx2
          · exact hφ0y_not.1 (heq.symm.trans hx1)
          · exact hφ0y_not.2 (heq.symm.trans hx2))
      (fun x hx y hy _ hadj => hprop0 x (hC1_sub hx) y hy.1 hadj)
    refine ⟨ψ, hψ_prop, fun i s hs hsi => ?_⟩
    cases i with
    | none =>
      have hsU : s ∉ U := fun hsU => Set.disjoint_left.mp hU_disj_C1 hsU hsi
      rw [hψ_C1 s hsi]; dsimp only [φ₀]; rw [hW_col s ⟨hs, hsU⟩, hσ_a0]
    | some D =>
      dsimp only [M] at hsi
      have hsU : s ∈ U := by_contra fun hsU => by
        obtain ⟨u, _, hDu⟩ := D.2
        exact (compIn_subset (hDu ▸ hsi)).2 (hW_sub_C1 ⟨hs, hsU⟩)
      exact hψ_U D s hsU hsi

-- ============================================================================
-- CASE 2: |W| = 3, p = 2 (V1 has size 2 with color a1, V2 = {w2} has color a2, |U| ≤ 3)
-- ============================================================================
private lemma case_W3_p2 {V : Type} [Fintype V] {G : SimpleGraph V}
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V →
      ∀ B : W → Set V, (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i, (G.induce (B i)).Connected) →
      (∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) →
      H.Colorable 6)
    {S A B U : Set V} (hsep : Separation G S A B) (hS6 : S.ncard ≤ 6)
    (hU_sub : U ⊆ S) (hW_card : (S \ U).ncard = 3)
    {φ : V → Fin 6} {cU a1 a2 : Fin 6}
    (ha1_ne : a1 ≠ cU) (ha2_ne : a2 ≠ cU) (ha12 : a1 ≠ a2)
    (hprop : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ x ≠ φ y)
    (hmono : ∀ u ∈ U, φ u = cU)
    (hW_cols : ∀ w ∈ S \ U, φ w = a1 ∨ φ w = a2)
    {w1 w2 : V} (hw1 : w1 ∈ S \ U) (hφw1 : φ w1 = a1)
    (hw2 : w2 ∈ S \ U) (hφw2 : φ w2 = a2)
    (hw2_uniq : ∀ w ∈ S \ U, φ w = a2 → w = w2)
    (hmax : ∀ φ' : V → Fin 6, (∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ' x ≠ φ' y) →
      (∃ c', ∀ u ∈ U, φ' u = c') → (φ' '' (S \ U)).ncard ≤ (φ '' (S \ U)).ncard) :
    G.Colorable 6 := by
  have hS_split : (S \ U).ncard + U.ncard = S.ncard := Set.ncard_sdiff_add_ncard_of_subset hU_sub
  have hU_le3 : U.ncard ≤ 3 := by omega
  -- Pick auxiliary color f ∉ {cU, a1, a2}
  obtain ⟨f, hf⟩ := exists_unused_color1 ({cU, a1, a2} : Finset (Fin 6))
    (by exact (Finset.card_insert_le _ _).trans (by exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
  have hf_cU : f ≠ cU := fun h => hf (by simp [h])
  have hf_a1 : f ≠ a1 := fun h => hf (by simp [h])
  have hf_a2 : f ≠ a2 := fun h => hf (by simp [h])
  have hf_notS : f ∉ φ '' S := by
    rintro ⟨s, hs, hsc⟩
    by_cases hsU : s ∈ U
    · exact hf_cU (hsc.symm.trans (hmono s hsU))
    · rcases hW_cols s ⟨hs, hsU⟩ with h1 | h2
      · exact hf_a1 (hsc.symm.trans h1)
      · exact hf_a2 (hsc.symm.trans h2)
  -- C1 = (a1, f)-component of w1 in G[A ∪ S]; contains all of V1 = {w ∈ W | φ w = a1}!
  let C1 := kempeComp G (A ∪ S) φ a1 f w1
  have hV1_sub_C1 : ∀ w ∈ S \ U, φ w = a1 → w ∈ C1 := fun w hw hφw =>
    extremal_kempe_connected hU_sub hprop hmono hmax ha1_ne hf_notS hw1 hw hφw1 hφw
  have hC1_sub : C1 ⊆ A ∪ S := kempeComp_subset
  have hw2_not_C1 : w2 ∉ C1 := fun h => by
    rcases kempeComp_color h with h1 | h2
    · exact ha12 (h1.symm.trans hφw2)
    · exact hf_a2 (h2.symm.trans hφw2)
  -- C2 = (a2, f)-component of w2 in G[(A ∪ S) \ C1]!
  let C2 := kempeComp G ((A ∪ S) \ C1) φ a2 f w2
  have hw2_in_C2 : w2 ∈ C2 := mem_kempeComp_self ⟨Or.inr hw2.1, hw2_not_C1⟩ (Or.inl hφw2)
  have hC2_sub : C2 ⊆ (A ∪ S) \ C1 := kempeComp_subset
  have hC12_disj : Disjoint C1 C2 := Set.disjoint_sdiff_right.mono_right hC2_sub
  let X := C1 ∪ C2
  have hX_sub : X ⊆ A ∪ S := Set.union_subset hC1_sub (hC2_sub.trans Set.sdiff_subset)
  have hU_disj_X : Disjoint U X := Set.disjoint_left.mpr fun u hu huX => by
    rcases huX with h1 | h2
    · rcases kempeComp_color h1 with hc | hc
      · exact ha1_ne (hc.symm.trans (hmono u hu))
      · exact hf_cU (hc.symm.trans (hmono u hu))
    · rcases kempeComp_color h2 with hc | hc
      · exact ha2_ne (hc.symm.trans (hmono u hu))
      · exact hf_cU (hc.symm.trans (hmono u hu))
  let Y := (A ∪ S) \ X
  let CompT := {D : Set V // ∃ u ∈ U, D = compIn G Y u}
  let ι := Fin 2 ⊕ CompT
  let M : ι → Set V := fun i => match i with
    | .inl 0 => C1
    | .inl 1 => C2
    | .inr D => D.1
  have hcard_CompT : Fintype.card CompT ≤ U.ncard := card_U_comps_le
  have hcard_ι : Fintype.card ι ≤ S.ncard := by
    dsimp only [ι]; rw [Fintype.card_sum, Fintype.card_fin]; omega
  refine gluing_of_faithful small hsep M hcard_ι ?_ ?_ ?_ ?_ ?_
  · intro i; cases i with
    | inl k => fin_cases k; exact hC1_sub; exact hC2_sub.trans Set.sdiff_subset
    | inr D => dsimp only [M]; obtain ⟨u, _, hDu⟩ := D.2; exact hDu.symm ▸ compIn_subset.trans Set.sdiff_subset
  · intro i j hij
    cases i with
    | inl k1 =>
      cases j with
      | inl k2 =>
        fin_cases k1 <;> fin_cases k2
        · exact (hij rfl).elim
        · exact hC12_disj
        · exact hC12_disj.symm
        · exact (hij rfl).elim
      | inr D =>
        obtain ⟨u, _, hDu⟩ := D.2
        have hDsub : D.1 ⊆ Y := hDu.symm ▸ compIn_subset
        fin_cases k1
        · exact (Set.disjoint_sdiff_right.mono_right hDsub).mono_left Set.subset_union_left
        · exact (Set.disjoint_sdiff_right.mono_right hDsub).mono_left Set.subset_union_right
    | inr D1 =>
      cases j with
      | inl k2 =>
        obtain ⟨u, _, hDu⟩ := D1.2
        have hDsub : D1.1 ⊆ Y := hDu.symm ▸ compIn_subset
        fin_cases k2
        · exact (Set.disjoint_sdiff_left.mono_left hDsub).mono_right Set.subset_union_left
        · exact (Set.disjoint_sdiff_left.mono_left hDsub).mono_right Set.subset_union_right
      | inr D2 =>
        dsimp only [M]
        obtain ⟨u1, _, h1⟩ := D1.2; obtain ⟨u2, _, h2⟩ := D2.2
        have hne : D1.1 ≠ D2.1 := fun h => hij (congrArg Sum.inr (Subtype.ext h))
        rw [h1, h2] at hne ⊢
        exact (compIn_eq_or_disjoint).resolve_left hne
  · intro i; cases i with
    | inl k =>
      fin_cases k
      · exact kempeComp_connected (Or.inr hw1.1) (Or.inl hφw1)
      · exact kempeComp_connected ⟨Or.inr hw2.1, hw2_not_C1⟩ (Or.inl hφw2)
    | inr D =>
      dsimp only [M]
      obtain ⟨u, hu, hDu⟩ := D.2
      rw [hDu]; exact compIn_connected ⟨Or.inr (hU_sub hu), Set.disjoint_left.mp hU_disj_X hu⟩
  · intro s hs
    by_cases hsU : s ∈ U
    · exact ⟨.inr ⟨compIn G Y s, s, hsU, rfl⟩,
        mem_compIn_self ⟨Or.inr hs, Set.disjoint_left.mp hU_disj_X hsU⟩⟩
    · rcases hW_cols s ⟨hs, hsU⟩ with h1 | h2
      · exact ⟨.inl 0, hV1_sub_C1 s ⟨hs, hsU⟩ h1⟩
      · exact ⟨.inl 1, hw2_uniq s ⟨hs, hsU⟩ h2 ▸ hw2_in_C2⟩
  · -- Faithfulness of M: split on γ (.inl 0) = γ (.inl 1) vs ≠!
    intro γ hγ_prop
    by_cases hγeq : γ (.inl 0) = γ (.inl 1)
    · -- C1 and C2 got the SAME color => NO edges between C1 and C2 in G1!
      have hno12 : ∀ x ∈ C1, ∀ y ∈ C2, ¬ G.Adj x y := fun x hx y hy hadj =>
        hγ_prop (.inl 0) (.inl 1) (fun h => by cases Sum.inl.inj h) ⟨x, hx, y, hy, hadj⟩ hγeq
      -- Colors used by γ on {inl 0, inl 1} ∪ CompT is at most 1 + card CompT ≤ 4!
      let used : Finset (Fin 6) := insert (γ (.inl 0)) (Finset.univ.image fun D : CompT => γ (.inr D))
      have hused_le : used.card ≤ 4 := by
        calc used.card ≤ (Finset.univ.image fun D : CompT => γ (.inr D)).card + 1 := Finset.card_insert_le _ _
          _ ≤ Fintype.card CompT + 1 := Nat.succ_le_succ Finset.card_image_le
          _ ≤ 4 := by omega
      obtain ⟨cfree1, cfree2, hcf12, hcf1, hcf2⟩ := exists_unused_color2 used hused_le
      have hcf1_0 : cfree1 ≠ γ (.inl 0) := fun h => hcf1 (h ▸ Finset.mem_insert_self ..)
      have hcf2_0 : cfree2 ≠ γ (.inl 0) := fun h => hcf2 (h ▸ Finset.mem_insert_self ..)
      have hcf1_D : ∀ D : CompT, γ (.inr D) ≠ cfree1 := fun D h =>
        hcf1 (Finset.mem_insert_of_mem (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ D)))
      have hcf2_D : ∀ D : CompT, γ (.inr D) ≠ cfree2 := fun D h =>
        hcf2 (Finset.mem_insert_of_mem (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ D)))
      -- Perm σ mapping f ↦ γ (.inl 0), a1 ↦ cfree1, a2 ↦ cfree2!
      let map3 : Fin 6 → Fin 6 := fun c => if c = f then γ (.inl 0) else if c = a1 then cfree1 else cfree2
      have hinj : Set.InjOn map3 ↑({f, a1, a2} : Finset (Fin 6)) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          simp only [map3, ↓reduceIte, hf_a1.symm, hf_a2.symm, ha12.symm] at hxy
        all_goals first | rfl | exact (hcf1_0 hxy.symm).elim | exact (hcf2_0 hxy.symm).elim |
          exact (hcf1_0 hxy).elim | exact (hcf2_0 hxy).elim |
          exact (hcf12 hxy).elim | exact (hcf12 hxy.symm).elim
      obtain ⟨σ, hσ⟩ := exists_perm_of_injOn ({f, a1, a2} : Finset (Fin 6)) map3 hinj
      have hσ_f : σ f = γ (.inl 0) := by simpa [map3] using hσ f (by simp)
      have hσ_a1 : σ a1 = cfree1 := by simpa [map3, hf_a1.symm] using hσ a1 (by simp)
      have hσ_a2 : σ a2 = cfree2 := by simpa [map3, hf_a2.symm, ha12.symm] using hσ a2 (by simp)
      let φ₀ : V → Fin 6 := fun v => σ (φ v)
      have hprop0 : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ₀ x ≠ φ₀ y := perm_proper hprop σ
      have hmono0 : ∀ u ∈ U, φ₀ u = σ cU := fun u hu => congrArg σ (hmono u hu)
      -- On C1 swap cfree1 ↔ γ(.inl 0); on C2 swap cfree2 ↔ γ(.inl 0)!
      let φX : V → Fin 6 := fun v =>
        if v ∈ C1 then swapColor cfree1 (γ (.inl 0)) (φ₀ v)
        else swapColor cfree2 (γ (.inl 0)) (φ₀ v)
      have hpropX : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → φX x ≠ φX y := by
        intro x hx y hy hadj
        rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
        · simp only [φX, if_pos hx1, if_pos hy1]
          exact fun h => hprop0 x (hC1_sub hx1) y (hC1_sub hy1) hadj (swapColor_injective _ _ h)
        · exact (hno12 x hx1 y hy2 hadj).elim
        · exact (hno12 y hy1 x hx2 hadj.symm).elim
        · have hx1 : x ∉ C1 := Set.disjoint_right.mp hC12_disj hx2
          have hy1 : y ∉ C1 := Set.disjoint_right.mp hC12_disj hy2
          simp only [φX, if_neg hx1, if_neg hy1]
          exact fun h => hprop0 x (hC2_sub hx2).1 y (hC2_sub hy2).1 hadj (swapColor_injective _ _ h)
      have hφX_C1 : ∀ x ∈ C1, φX x = cfree1 ∨ φX x = γ (.inl 0) := fun x hx => by
        simp only [φX, if_pos hx]
        refine swapColor_mem_pair ?_
        rcases kempeComp_color hx with h1 | h2
        · left; dsimp only [φ₀]; rw [h1, hσ_a1]
        · right; dsimp only [φ₀]; rw [h2, hσ_f]
      have hφX_C2 : ∀ x ∈ C2, φX x = cfree2 ∨ φX x = γ (.inl 0) := fun x hx => by
        have hx1 : x ∉ C1 := Set.disjoint_right.mp hC12_disj hx
        simp only [φX, if_neg hx1]
        refine swapColor_mem_pair ?_
        rcases kempeComp_color hx with h1 | h2
        · left; dsimp only [φ₀]; rw [h1, hσ_a2]
        · right; dsimp only [φ₀]; rw [h2, hσ_f]
      obtain ⟨ψ, hψ_prop, hψ_X, hψ_U⟩ := recolor_with_U_comps hU_sub hX_sub hU_disj_X
        hprop0 hmono0 hpropX (fun D => γ (.inr D))
        (fun x hx D y hy hadj => by
          obtain ⟨u, _, hDu⟩ := D.2
          have hyY : y ∈ Y := compIn_subset (hDu ▸ hy)
          rcases hx with hx1 | hx2
          · -- x ∈ C1, y ∈ D ⊆ Y
            have hφy_not : φ y ≠ a1 ∧ φ y ≠ f := ⟨fun h => hyY.2 (Or.inl (kempeComp_closed_adj hx1 hyY.1 hadj (Or.inl h))),
              fun h => hyY.2 (Or.inl (kempeComp_closed_adj hx1 hyY.1 hadj (Or.inr h)))⟩
            have hφ0y_not : φ₀ y ≠ cfree1 ∧ φ₀ y ≠ γ (.inl 0) :=
              ⟨fun h => hφy_not.1 (σ.injective (h.trans hσ_a1.symm)),
               fun h => hφy_not.2 (σ.injective (h.trans hσ_f.symm))⟩
            have hγ_ne : γ (.inr D) ≠ γ (.inl 0) :=
              (hγ_prop (.inl 0) (.inr D) (by simp) ⟨x, hx1, y, hy, hadj⟩).symm
            intro heq; dsimp only [swapColor] at heq
            split_ifs at heq with h1 h2
            · rcases hφX_C1 x hx1 with h | h
              · exact hcf1_D D (heq.symm.trans h)
              · exact hγ_ne (heq.symm.trans h)
            · rcases hφX_C1 x hx1 with h | h
              · exact ha1_ne (σ.injective (hσ_a1.trans (h.symm.trans heq)))
              · exact hf_cU (σ.injective (hσ_f.trans (h.symm.trans heq)))
            · rcases hφX_C1 x hx1 with h | h
              · exact hφ0y_not.1 (heq.symm.trans h)
              · exact hφ0y_not.2 (heq.symm.trans h)
          · -- x ∈ C2, y ∈ D ⊆ Y (so y ∈ (A ∪ S) \ C1!)
            have hy_notC1 : y ∈ (A ∪ S) \ C1 := ⟨hyY.1, fun h => hyY.2 (Or.inl h)⟩
            have hφy_not : φ y ≠ a2 ∧ φ y ≠ f := ⟨fun h => hyY.2 (Or.inr (kempeComp_closed_adj hx2 hy_notC1 hadj (Or.inl h))),
              fun h => hyY.2 (Or.inr (kempeComp_closed_adj hx2 hy_notC1 hadj (Or.inr h)))⟩
            have hφ0y_not : φ₀ y ≠ cfree2 ∧ φ₀ y ≠ γ (.inl 0) :=
              ⟨fun h => hφy_not.1 (σ.injective (h.trans hσ_a2.symm)),
               fun h => hφy_not.2 (σ.injective (h.trans hσ_f.symm))⟩
            have hγ_ne : γ (.inr D) ≠ γ (.inl 0) := by
              rw [hγeq]; exact (hγ_prop (.inl 1) (.inr D) (by simp) ⟨x, hx2, y, hy, hadj⟩).symm
            intro heq; dsimp only [swapColor] at heq
            split_ifs at heq with h1 h2
            · rcases hφX_C2 x hx2 with h | h
              · exact hcf2_D D (heq.symm.trans h)
              · exact hγ_ne (heq.symm.trans h)
            · rcases hφX_C2 x hx2 with h | h
              · exact ha2_ne (σ.injective (hσ_a2.trans (h.symm.trans heq)))
              · exact hf_cU (σ.injective (hσ_f.trans (h.symm.trans heq)))
            · rcases hφX_C2 x hx2 with h | h
              · exact hφ0y_not.1 (heq.symm.trans h)
              · exact hφ0y_not.2 (heq.symm.trans h))
        (fun x hx y hy _ hadj => by
          rcases hx with hx1 | hx2
          · have hφy_not : φ y ≠ a1 ∧ φ y ≠ f := ⟨fun h => hy.2 (Or.inl (kempeComp_closed_adj hx1 hy.1 hadj (Or.inl h))),
              fun h => hy.2 (Or.inl (kempeComp_closed_adj hx1 hy.1 hadj (Or.inr h)))⟩
            rcases hφX_C1 x hx1 with h | h
            · rw [h]; exact fun heq => hφy_not.1 (σ.injective (heq.symm.trans hσ_a1.symm))
            · rw [h]; exact fun heq => hφy_not.2 (σ.injective (heq.symm.trans hσ_f.symm))
          · have hy_notC1 : y ∈ (A ∪ S) \ C1 := ⟨hy.1, fun h => hy.2 (Or.inl h)⟩
            have hφy_not : φ y ≠ a2 ∧ φ y ≠ f := ⟨fun h => hy.2 (Or.inr (kempeComp_closed_adj hx2 hy_notC1 hadj (Or.inl h))),
              fun h => hy.2 (Or.inr (kempeComp_closed_adj hx2 hy_notC1 hadj (Or.inr h)))⟩
            rcases hφX_C2 x hx2 with h | h
            · rw [h]; exact fun heq => hφy_not.1 (σ.injective (heq.symm.trans hσ_a2.symm))
            · rw [h]; exact fun heq => hφy_not.2 (σ.injective (heq.symm.trans hσ_f.symm)))
      refine ⟨ψ, hψ_prop, fun i s hs hsi => ?_⟩
      cases i with
      | inl k =>
        fin_cases k
        · change s ∈ C1 at hsi
          have hφs : φ s = a1 := by
            rcases kempeComp_color hsi with h1 | h2
            · exact h1
            · exact (hf_notS ⟨s, hs, h2⟩).elim
          change ψ s = γ (.inl 0)
          rw [hψ_X s (Or.inl hsi)]; simp only [φX, if_pos hsi, φ₀, hφs, hσ_a1, swapColor_self_left]
        · change s ∈ C2 at hsi
          have hφs : φ s = a2 := by
            rcases kempeComp_color hsi with h1 | h2
            · exact h1
            · exact (hf_notS ⟨s, hs, h2⟩).elim
          have hs1 : s ∉ C1 := Set.disjoint_right.mp hC12_disj hsi
          change ψ s = γ (.inl 1)
          rw [hψ_X s (Or.inr hsi)]; simp only [φX, if_neg hs1, φ₀, hφs, hσ_a2, swapColor_self_left, ← hγeq]
      | inr D =>
        dsimp only [M] at hsi
        have hsU : s ∈ U := by_contra fun hsU => by
          obtain ⟨u, _, hDu⟩ := D.2
          have hnotX := (compIn_subset (hDu ▸ hsi)).2
          rcases hW_cols s ⟨hs, hsU⟩ with h1 | h2
          · exact hnotX (Or.inl (hV1_sub_C1 s ⟨hs, hsU⟩ h1))
          · exact hnotX (Or.inr (hw2_uniq s ⟨hs, hsU⟩ h2 ▸ hw2_in_C2))
        exact hψ_U D s hsU hsi
    · -- γ (.inl 0) ≠ γ (.inl 1): total colors used ≤ 2 + card CompT ≤ 5 < 6!
      let used : Finset (Fin 6) := Finset.univ.image γ
      have hused_le : used.card ≤ 5 := by
        calc used.card ≤ Fintype.card ι := Finset.card_image_le
          _ = 2 + Fintype.card CompT := by dsimp only [ι]; rw [Fintype.card_sum, Fintype.card_fin]
          _ ≤ 5 := by omega
      obtain ⟨cfree, hcfree⟩ := exists_unused_color1 used hused_le
      have hcfree_ne : ∀ i : ι, γ i ≠ cfree := fun i h => hcfree (h ▸ Finset.mem_image_of_mem γ (Finset.mem_univ i))
      -- Perm σ mapping a1 ↦ γ(.inl 0), a2 ↦ γ(.inl 1), f ↦ cfree!
      let map3 : Fin 6 → Fin 6 := fun c => if c = a1 then γ (.inl 0) else if c = a2 then γ (.inl 1) else cfree
      have hinj : Set.InjOn map3 ↑({a1, a2, f} : Finset (Fin 6)) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          simp only [map3, ↓reduceIte, ha12.symm, hf_a1, hf_a2] at hxy
        all_goals first | rfl | exact (hγeq hxy).elim | exact (hγeq hxy.symm).elim |
          exact (hcfree_ne (.inl 0) hxy).elim | exact (hcfree_ne (.inl 0) hxy.symm).elim |
          exact (hcfree_ne (.inl 1) hxy).elim | exact (hcfree_ne (.inl 1) hxy.symm).elim
      obtain ⟨σ, hσ⟩ := exists_perm_of_injOn ({a1, a2, f} : Finset (Fin 6)) map3 hinj
      have hσ_a1 : σ a1 = γ (.inl 0) := by simpa [map3] using hσ a1 (by simp)
      have hσ_a2 : σ a2 = γ (.inl 1) := by simpa [map3, ha12.symm] using hσ a2 (by simp)
      have hσ_f : σ f = cfree := by simpa [map3, hf_a1, hf_a2] using hσ f (by simp)
      let φ₀ : V → Fin 6 := fun v => σ (φ v)
      have hprop0 : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ₀ x ≠ φ₀ y := perm_proper hprop σ
      have hmono0 : ∀ u ∈ U, φ₀ u = σ cU := fun u hu => congrArg σ (hmono u hu)
      obtain ⟨ψ, hψ_prop, hψ_X, hψ_U⟩ := recolor_with_U_comps hU_sub hX_sub hU_disj_X
        hprop0 hmono0 (fun x hx y hy e => hprop0 x (hX_sub hx) y (hX_sub hy) e)
        (fun D => γ (.inr D))
        (fun x hx D y hy hadj => by
          obtain ⟨u, _, hDu⟩ := D.2
          have hyY : y ∈ Y := compIn_subset (hDu ▸ hy)
          rcases hx with hx1 | hx2
          · have hφy_not : φ y ≠ a1 ∧ φ y ≠ f := ⟨fun h => hyY.2 (Or.inl (kempeComp_closed_adj hx1 hyY.1 hadj (Or.inl h))),
              fun h => hyY.2 (Or.inl (kempeComp_closed_adj hx1 hyY.1 hadj (Or.inr h)))⟩
            have hφ0x : φ₀ x = γ (.inl 0) ∨ φ₀ x = cfree := by
              rcases kempeComp_color hx1 with h1 | h2
              · left; dsimp only [φ₀]; rw [h1, hσ_a1]
              · right; dsimp only [φ₀]; rw [h2, hσ_f]
            have hφ0y_not : φ₀ y ≠ γ (.inl 0) ∧ φ₀ y ≠ cfree :=
              ⟨fun h => hφy_not.1 (σ.injective (h.trans hσ_a1.symm)),
               fun h => hφy_not.2 (σ.injective (h.trans hσ_f.symm))⟩
            have hγ_ne : γ (.inr D) ≠ γ (.inl 0) :=
              (hγ_prop (.inl 0) (.inr D) (by simp) ⟨x, hx1, y, hy, hadj⟩).symm
            intro heq; dsimp only [swapColor] at heq
            split_ifs at heq with h1 h2
            · rcases hφ0x with h | h
              · exact hγ_ne (heq.symm.trans h)
              · exact hcfree_ne (.inr D) (heq.symm.trans h)
            · rcases hφ0x with h | h
              · exact ha1_ne (σ.injective (hσ_a1.trans (h.symm.trans heq)))
              · exact hf_cU (σ.injective (hσ_f.trans (h.symm.trans heq)))
            · rcases hφ0x with h | h
              · exact hφ0y_not.1 (heq.symm.trans h)
              · exact hφ0y_not.2 (heq.symm.trans h)
          · have hy_notC1 : y ∈ (A ∪ S) \ C1 := ⟨hyY.1, fun h => hyY.2 (Or.inl h)⟩
            have hφy_not : φ y ≠ a2 ∧ φ y ≠ f := ⟨fun h => hyY.2 (Or.inr (kempeComp_closed_adj hx2 hy_notC1 hadj (Or.inl h))),
              fun h => hyY.2 (Or.inr (kempeComp_closed_adj hx2 hy_notC1 hadj (Or.inr h)))⟩
            have hφ0x : φ₀ x = γ (.inl 1) ∨ φ₀ x = cfree := by
              rcases kempeComp_color hx2 with h1 | h2
              · left; dsimp only [φ₀]; rw [h1, hσ_a2]
              · right; dsimp only [φ₀]; rw [h2, hσ_f]
            have hφ0y_not : φ₀ y ≠ γ (.inl 1) ∧ φ₀ y ≠ cfree :=
              ⟨fun h => hφy_not.1 (σ.injective (h.trans hσ_a2.symm)),
               fun h => hφy_not.2 (σ.injective (h.trans hσ_f.symm))⟩
            have hγ_ne : γ (.inr D) ≠ γ (.inl 1) :=
              (hγ_prop (.inl 1) (.inr D) (by simp) ⟨x, hx2, y, hy, hadj⟩).symm
            intro heq; dsimp only [swapColor] at heq
            split_ifs at heq with h1 h2
            · rcases hφ0x with h | h
              · exact hγ_ne (heq.symm.trans h)
              · exact hcfree_ne (.inr D) (heq.symm.trans h)
            · rcases hφ0x with h | h
              · exact ha2_ne (σ.injective (hσ_a2.trans (h.symm.trans heq)))
              · exact hf_cU (σ.injective (hσ_f.trans (h.symm.trans heq)))
            · rcases hφ0x with h | h
              · exact hφ0y_not.1 (heq.symm.trans h)
              · exact hφ0y_not.2 (heq.symm.trans h))
        (fun x hx y hy _ hadj => hprop0 x (hX_sub hx) y hy.1 hadj)
      refine ⟨ψ, hψ_prop, fun i s hs hsi => ?_⟩
      cases i with
      | inl k =>
        fin_cases k
        · change s ∈ C1 at hsi
          have hφs : φ s = a1 := by
            rcases kempeComp_color hsi with h1 | h2
            · exact h1
            · exact (hf_notS ⟨s, hs, h2⟩).elim
          change ψ s = γ (.inl 0)
          rw [hψ_X s (Or.inl hsi)]; dsimp only [φ₀]; rw [hφs, hσ_a1]
        · change s ∈ C2 at hsi
          have hφs : φ s = a2 := by
            rcases kempeComp_color hsi with h1 | h2
            · exact h1
            · exact (hf_notS ⟨s, hs, h2⟩).elim
          change ψ s = γ (.inl 1)
          rw [hψ_X s (Or.inr hsi)]; dsimp only [φ₀]; rw [hφs, hσ_a2]
      | inr D =>
        dsimp only [M] at hsi
        have hsU : s ∈ U := by_contra fun hsU => by
          obtain ⟨u, _, hDu⟩ := D.2
          have hnotX := (compIn_subset (hDu ▸ hsi)).2
          rcases hW_cols s ⟨hs, hsU⟩ with h1 | h2
          · exact hnotX (Or.inl (hV1_sub_C1 s ⟨hs, hsU⟩ h1))
          · exact hnotX (Or.inr (hw2_uniq s ⟨hs, hsU⟩ h2 ▸ hw2_in_C2))
        exact hψ_U D s hsU hsi

-- ============================================================================
-- CASE 3: |W| = 4, p = 2 (|S| = 6, |U| = 2, alpha(G[S]) = 2, sizes (2, 2))
-- ============================================================================
private lemma case_W4_p2 {V : Type} [Fintype V] {G : SimpleGraph V}
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V →
      ∀ B : W → Set V, (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i, (G.induce (B i)).Connected) →
      (∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) →
      H.Colorable 6)
    {S A B U : Set V} (hsep : Separation G S A B) (hS6 : S.ncard ≤ 6)
    (hU_sub : U ⊆ S) (hU_ge2 : 2 ≤ U.ncard) (hW_card : (S \ U).ncard = 4)
    (hα2 : ∀ I : Set V, I ⊆ S → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.ncard ≤ 2)
    {φ : V → Fin 6} {cU a1 a2 : Fin 6}
    (ha1_ne : a1 ≠ cU) (ha2_ne : a2 ≠ cU) (ha12 : a1 ≠ a2)
    (hprop : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ x ≠ φ y)
    (hmono : ∀ u ∈ U, φ u = cU)
    (hW_cols : ∀ w ∈ S \ U, φ w = a1 ∨ φ w = a2)
    {w1 w2 : V} (hw1 : w1 ∈ S \ U) (hφw1 : φ w1 = a1)
    (hw2 : w2 ∈ S \ U) (hφw2 : φ w2 = a2)
    (hmax : ∀ φ' : V → Fin 6, (∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ' x ≠ φ' y) →
      (∃ c', ∀ u ∈ U, φ' u = c') → (φ' '' (S \ U)).ncard ≤ (φ '' (S \ U)).ncard) :
    G.Colorable 6 := by
  have hS_split : (S \ U).ncard + U.ncard = S.ncard := Set.ncard_sdiff_add_ncard_of_subset hU_sub
  have hU_eq2 : U.ncard = 2 := by omega
  have hS_eq6 : S.ncard = 6 := by omega
  -- Pick two distinct auxiliary colors f1, f2 ∉ {cU, a1, a2}
  have hcard3 : ({cU, a1, a2} : Finset (Fin 6)).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  obtain ⟨f1, f2, hf12, hf1, hf2⟩ := exists_unused_color2 ({cU, a1, a2} : Finset (Fin 6)) hcard3
  have hf1_cU : f1 ≠ cU := fun h => hf1 (by simp [h])
  have hf1_a1 : f1 ≠ a1 := fun h => hf1 (by simp [h])
  have hf1_a2 : f1 ≠ a2 := fun h => hf1 (by simp [h])
  have hf2_cU : f2 ≠ cU := fun h => hf2 (by simp [h])
  have hf2_a1 : f2 ≠ a1 := fun h => hf2 (by simp [h])
  have hf2_a2 : f2 ≠ a2 := fun h => hf2 (by simp [h])
  have hf1_notS : f1 ∉ φ '' S := by
    rintro ⟨s, hs, hsc⟩
    by_cases hsU : s ∈ U
    · exact hf1_cU (hsc.symm.trans (hmono s hsU))
    · rcases hW_cols s ⟨hs, hsU⟩ with h1 | h2
      · exact hf1_a1 (hsc.symm.trans h1)
      · exact hf1_a2 (hsc.symm.trans h2)
  have hf2_notS : f2 ∉ φ '' S := by
    rintro ⟨s, hs, hsc⟩
    by_cases hsU : s ∈ U
    · exact hf2_cU (hsc.symm.trans (hmono s hsU))
    · rcases hW_cols s ⟨hs, hsU⟩ with h1 | h2
      · exact hf2_a1 (hsc.symm.trans h1)
      · exact hf2_a2 (hsc.symm.trans h2)
  let C1 := kempeComp G (A ∪ S) φ a1 f1 w1
  let C2 := kempeComp G (A ∪ S) φ a2 f2 w2
  have hV1_sub_C1 : ∀ w ∈ S \ U, φ w = a1 → w ∈ C1 := fun w hw hφw =>
    extremal_kempe_connected hU_sub hprop hmono hmax ha1_ne hf1_notS hw1 hw hφw1 hφw
  have hV2_sub_C2 : ∀ w ∈ S \ U, φ w = a2 → w ∈ C2 := fun w hw hφw =>
    extremal_kempe_connected hU_sub hprop hmono hmax ha2_ne hf2_notS hw2 hw hφw2 hφw
  have hC1_sub : C1 ⊆ A ∪ S := kempeComp_subset
  have hC2_sub : C2 ⊆ A ∪ S := kempeComp_subset
  have hC12_disj : Disjoint C1 C2 := Set.disjoint_left.mpr fun v hv1 hv2 => by
    rcases kempeComp_color hv1 with h1 | h1 <;> rcases kempeComp_color hv2 with h2 | h2
    · exact ha12 (h1.symm.trans h2)
    · exact hf2_a1 (h2.symm.trans h1)
    · exact hf1_a2 (h1.symm.trans h2)
    · exact hf12 (h1.symm.trans h2)
  -- There MUST be an edge between C1 and C2 (else S \ U is an independent set of size 4 > 2!)
  have hC12_adj : ∃ x ∈ C1, ∃ y ∈ C2, G.Adj x y := by
    by_contra hno
    push Not at hno
    have hind : ∀ x ∈ S \ U, ∀ y ∈ S \ U, ¬ G.Adj x y := by
      intro x hx y hy hadj
      rcases hW_cols x hx with hx1 | hx2 <;> rcases hW_cols y hy with hy1 | hy2
      · exact hprop x (Or.inr hx.1) y (Or.inr hy.1) hadj (hx1.trans hy1.symm)
      · exact hno x (hV1_sub_C1 x hx hx1) y (hV2_sub_C2 y hy hy2) hadj
      · exact hno y (hV1_sub_C1 y hy hy1) x (hV2_sub_C2 x hx hx2) hadj.symm
      · exact hprop x (Or.inr hx.1) y (Or.inr hy.1) hadj (hx2.trans hy2.symm)
    have hle := hα2 (S \ U) Set.sdiff_subset hind
    omega
  let X := C1 ∪ C2
  have hX_sub : X ⊆ A ∪ S := Set.union_subset hC1_sub hC2_sub
  have hU_disj_X : Disjoint U X := Set.disjoint_left.mpr fun u hu huX => by
    rcases huX with h1 | h2
    · rcases kempeComp_color h1 with hc | hc
      · exact ha1_ne (hc.symm.trans (hmono u hu))
      · exact hf1_cU (hc.symm.trans (hmono u hu))
    · rcases kempeComp_color h2 with hc | hc
      · exact ha2_ne (hc.symm.trans (hmono u hu))
      · exact hf2_cU (hc.symm.trans (hmono u hu))
  let Y := (A ∪ S) \ X
  let CompT := {D : Set V // ∃ u ∈ U, D = compIn G Y u}
  let ι := Fin 2 ⊕ CompT
  let M : ι → Set V := fun i => match i with
    | .inl 0 => C1
    | .inl 1 => C2
    | .inr D => D.1
  have hcard_CompT : Fintype.card CompT ≤ U.ncard := card_U_comps_le
  have hcard_ι : Fintype.card ι ≤ S.ncard := by
    dsimp only [ι]; rw [Fintype.card_sum, Fintype.card_fin]; omega
  refine gluing_of_faithful small hsep M hcard_ι ?_ ?_ ?_ ?_ ?_
  · intro i; cases i with
    | inl k => fin_cases k; exact hC1_sub; exact hC2_sub
    | inr D => dsimp only [M]; obtain ⟨u, _, hDu⟩ := D.2; exact hDu.symm ▸ compIn_subset.trans Set.sdiff_subset
  · intro i j hij
    cases i with
    | inl k1 =>
      cases j with
      | inl k2 =>
        fin_cases k1 <;> fin_cases k2
        · exact (hij rfl).elim
        · exact hC12_disj
        · exact hC12_disj.symm
        · exact (hij rfl).elim
      | inr D =>
        obtain ⟨u, _, hDu⟩ := D.2
        have hDsub : D.1 ⊆ Y := hDu.symm ▸ compIn_subset
        fin_cases k1
        · exact (Set.disjoint_sdiff_right.mono_right hDsub).mono_left Set.subset_union_left
        · exact (Set.disjoint_sdiff_right.mono_right hDsub).mono_left Set.subset_union_right
    | inr D1 =>
      cases j with
      | inl k2 =>
        obtain ⟨u, _, hDu⟩ := D1.2
        have hDsub : D1.1 ⊆ Y := hDu.symm ▸ compIn_subset
        fin_cases k2
        · exact (Set.disjoint_sdiff_left.mono_left hDsub).mono_right Set.subset_union_left
        · exact (Set.disjoint_sdiff_left.mono_left hDsub).mono_right Set.subset_union_right
      | inr D2 =>
        dsimp only [M]
        obtain ⟨u1, _, h1⟩ := D1.2; obtain ⟨u2, _, h2⟩ := D2.2
        have hne : D1.1 ≠ D2.1 := fun h => hij (congrArg Sum.inr (Subtype.ext h))
        rw [h1, h2] at hne ⊢
        exact (compIn_eq_or_disjoint).resolve_left hne
  · intro i; cases i with
    | inl k =>
      fin_cases k
      · exact kempeComp_connected (Or.inr hw1.1) (Or.inl hφw1)
      · exact kempeComp_connected (Or.inr hw2.1) (Or.inl hφw2)
    | inr D =>
      dsimp only [M]
      obtain ⟨u, hu, hDu⟩ := D.2
      rw [hDu]; exact compIn_connected ⟨Or.inr (hU_sub hu), Set.disjoint_left.mp hU_disj_X hu⟩
  · intro s hs
    by_cases hsU : s ∈ U
    · exact ⟨.inr ⟨compIn G Y s, s, hsU, rfl⟩,
        mem_compIn_self ⟨Or.inr hs, Set.disjoint_left.mp hU_disj_X hsU⟩⟩
    · rcases hW_cols s ⟨hs, hsU⟩ with h1 | h2
      · exact ⟨.inl 0, hV1_sub_C1 s ⟨hs, hsU⟩ h1⟩
      · exact ⟨.inl 1, hV2_sub_C2 s ⟨hs, hsU⟩ h2⟩
  · -- Faithfulness of M: γ (.inl 0) ≠ γ (.inl 1) by hC12_adj, and at most 4 colors used!
    intro γ hγ_prop
    have hγ01 : γ (.inl 0) ≠ γ (.inl 1) := hγ_prop (.inl 0) (.inl 1) (fun h => by cases Sum.inl.inj h) hC12_adj
    let used : Finset (Fin 6) := Finset.univ.image γ
    have hused_le : used.card ≤ 4 := by
      calc used.card ≤ Fintype.card ι := Finset.card_image_le
        _ = 2 + Fintype.card CompT := by dsimp only [ι]; rw [Fintype.card_sum, Fintype.card_fin]
        _ ≤ 4 := by omega
    obtain ⟨cf1, cf2, hcf12, hcf1, hcf2⟩ := exists_unused_color2 used hused_le
    have hcf1_ne : ∀ i : ι, γ i ≠ cf1 := fun i h => hcf1 (h ▸ Finset.mem_image_of_mem γ (Finset.mem_univ i))
    have hcf2_ne : ∀ i : ι, γ i ≠ cf2 := fun i h => hcf2 (h ▸ Finset.mem_image_of_mem γ (Finset.mem_univ i))
    let map4 : Fin 6 → Fin 6 := fun c =>
      if c = a1 then γ (.inl 0) else if c = a2 then γ (.inl 1) else if c = f1 then cf1 else cf2
    have hinj : Set.InjOn map4 ↑({a1, a2, f1, f2} : Finset (Fin 6)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        simp only [map4, ↓reduceIte, ha12.symm, hf1_a1, hf1_a2, hf2_a1, hf2_a2, hf12.symm] at hxy
      all_goals first | rfl |
        exact (hγ01 hxy).elim | exact (hγ01 hxy.symm).elim |
        exact (hcf1_ne (.inl 0) hxy).elim | exact (hcf1_ne (.inl 0) hxy.symm).elim |
        exact (hcf1_ne (.inl 1) hxy).elim | exact (hcf1_ne (.inl 1) hxy.symm).elim |
        exact (hcf2_ne (.inl 0) hxy).elim | exact (hcf2_ne (.inl 0) hxy.symm).elim |
        exact (hcf2_ne (.inl 1) hxy).elim | exact (hcf2_ne (.inl 1) hxy.symm).elim |
        exact (hcf12 hxy).elim | exact (hcf12 hxy.symm).elim
    obtain ⟨σ, hσ⟩ := exists_perm_of_injOn ({a1, a2, f1, f2} : Finset (Fin 6)) map4 hinj
    have hσ_a1 : σ a1 = γ (.inl 0) := by simpa [map4] using hσ a1 (by simp)
    have hσ_a2 : σ a2 = γ (.inl 1) := by simpa [map4, ha12.symm] using hσ a2 (by simp)
    have hσ_f1 : σ f1 = cf1 := by simpa [map4, hf1_a1, hf1_a2] using hσ f1 (by simp)
    have hσ_f2 : σ f2 = cf2 := by simpa [map4, hf2_a1, hf2_a2, hf12.symm] using hσ f2 (by simp)
    let φ₀ : V → Fin 6 := fun v => σ (φ v)
    have hprop0 : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ₀ x ≠ φ₀ y := perm_proper hprop σ
    have hmono0 : ∀ u ∈ U, φ₀ u = σ cU := fun u hu => congrArg σ (hmono u hu)
    obtain ⟨ψ, hψ_prop, hψ_X, hψ_U⟩ := recolor_with_U_comps hU_sub hX_sub hU_disj_X
      hprop0 hmono0 (fun x hx y hy e => hprop0 x (hX_sub hx) y (hX_sub hy) e)
      (fun D => γ (.inr D))
      (fun x hx D y hy hadj => by
        obtain ⟨u, _, hDu⟩ := D.2
        have hyY : y ∈ Y := compIn_subset (hDu ▸ hy)
        rcases hx with hx1 | hx2
        · have hφy_not : φ y ≠ a1 ∧ φ y ≠ f1 :=
            ⟨fun h => hyY.2 (Or.inl (kempeComp_closed_adj hx1 hyY.1 hadj (Or.inl h))),
             fun h => hyY.2 (Or.inl (kempeComp_closed_adj hx1 hyY.1 hadj (Or.inr h)))⟩
          have hφ0x : φ₀ x = γ (.inl 0) ∨ φ₀ x = cf1 := by
            rcases kempeComp_color hx1 with h1 | h2
            · left; dsimp only [φ₀]; rw [h1, hσ_a1]
            · right; dsimp only [φ₀]; rw [h2, hσ_f1]
          have hφ0y_not : φ₀ y ≠ γ (.inl 0) ∧ φ₀ y ≠ cf1 :=
            ⟨fun h => hφy_not.1 (σ.injective (h.trans hσ_a1.symm)),
             fun h => hφy_not.2 (σ.injective (h.trans hσ_f1.symm))⟩
          have hγ_ne : γ (.inr D) ≠ γ (.inl 0) :=
            (hγ_prop (.inl 0) (.inr D) (by simp) ⟨x, hx1, y, hy, hadj⟩).symm
          intro heq; dsimp only [swapColor] at heq
          split_ifs at heq with h1 h2
          · rcases hφ0x with h | h
            · exact hγ_ne (heq.symm.trans h)
            · exact hcf1_ne (.inr D) (heq.symm.trans h)
          · rcases hφ0x with h | h
            · exact ha1_ne (σ.injective (hσ_a1.trans (h.symm.trans heq)))
            · exact hf1_cU (σ.injective (hσ_f1.trans (h.symm.trans heq)))
          · rcases hφ0x with h | h
            · exact hφ0y_not.1 (heq.symm.trans h)
            · exact hφ0y_not.2 (heq.symm.trans h)
        · have hφy_not : φ y ≠ a2 ∧ φ y ≠ f2 :=
            ⟨fun h => hyY.2 (Or.inr (kempeComp_closed_adj hx2 hyY.1 hadj (Or.inl h))),
             fun h => hyY.2 (Or.inr (kempeComp_closed_adj hx2 hyY.1 hadj (Or.inr h)))⟩
          have hφ0x : φ₀ x = γ (.inl 1) ∨ φ₀ x = cf2 := by
            rcases kempeComp_color hx2 with h1 | h2
            · left; dsimp only [φ₀]; rw [h1, hσ_a2]
            · right; dsimp only [φ₀]; rw [h2, hσ_f2]
          have hφ0y_not : φ₀ y ≠ γ (.inl 1) ∧ φ₀ y ≠ cf2 :=
            ⟨fun h => hφy_not.1 (σ.injective (h.trans hσ_a2.symm)),
             fun h => hφy_not.2 (σ.injective (h.trans hσ_f2.symm))⟩
          have hγ_ne : γ (.inr D) ≠ γ (.inl 1) :=
            (hγ_prop (.inl 1) (.inr D) (by simp) ⟨x, hx2, y, hy, hadj⟩).symm
          intro heq; dsimp only [swapColor] at heq
          split_ifs at heq with h1 h2
          · rcases hφ0x with h | h
            · exact hγ_ne (heq.symm.trans h)
            · exact hcf2_ne (.inr D) (heq.symm.trans h)
          · rcases hφ0x with h | h
            · exact ha2_ne (σ.injective (hσ_a2.trans (h.symm.trans heq)))
            · exact hf2_cU (σ.injective (hσ_f2.trans (h.symm.trans heq)))
          · rcases hφ0x with h | h
            · exact hφ0y_not.1 (heq.symm.trans h)
            · exact hφ0y_not.2 (heq.symm.trans h))
      (fun x hx y hy _ hadj => hprop0 x (hX_sub hx) y hy.1 hadj)
    refine ⟨ψ, hψ_prop, fun i s hs hsi => ?_⟩
    cases i with
    | inl k =>
      fin_cases k
      · change s ∈ C1 at hsi
        have hφs : φ s = a1 := by
          rcases kempeComp_color hsi with h1 | h2
          · exact h1
          · exact (hf1_notS ⟨s, hs, h2⟩).elim
        change ψ s = γ (.inl 0)
        rw [hψ_X s (Or.inl hsi)]; dsimp only [φ₀]; rw [hφs, hσ_a1]
      · change s ∈ C2 at hsi
        have hφs : φ s = a2 := by
          rcases kempeComp_color hsi with h1 | h2
          · exact h1
          · exact (hf2_notS ⟨s, hs, h2⟩).elim
        change ψ s = γ (.inl 1)
        rw [hψ_X s (Or.inr hsi)]; dsimp only [φ₀]; rw [hφs, hσ_a2]
    | inr D =>
      dsimp only [M] at hsi
      have hsU : s ∈ U := by_contra fun hsU => by
        obtain ⟨u, _, hDu⟩ := D.2
        have hnotX := (compIn_subset (hDu ▸ hsi)).2
        rcases hW_cols s ⟨hs, hsU⟩ with h1 | h2
        · exact hnotX (Or.inl (hV1_sub_C1 s ⟨hs, hsU⟩ h1))
        · exact hnotX (Or.inr (hV2_sub_C2 s ⟨hs, hsU⟩ h2))
      exact hψ_U D s hsU hsi

-- ============================================================================
-- CASE 4: |W| = 4, p = 3 (|S| = 6, |U| = 2, alpha(G[S]) = 2, sizes (2, 1, 1))
-- ============================================================================

-- Helper: any 3 distinct vertices in S cannot be pairwise nonadjacent when alpha(G[S]) ≤ 2
private lemma adj_of_three_in_S {V : Type} [Fintype V] {G : SimpleGraph V} {S : Set V}
    (hα2 : ∀ I : Set V, I ⊆ S → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.ncard ≤ 2)
    {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnxy : ¬ G.Adj x y) : G.Adj x z ∨ G.Adj y z := by
  by_contra h
  push Not at h
  have hind : ∀ u ∈ ({x, y, z} : Set V), ∀ v ∈ ({x, y, z} : Set V), ¬ G.Adj u v := by
    intro u hu v hv hadj
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact G.loopless.irrefl _ hadj
    · exact hnxy hadj
    · exact h.1 hadj
    · exact hnxy hadj.symm
    · exact G.loopless.irrefl _ hadj
    · exact h.2 hadj
    · exact h.1 hadj.symm
    · exact h.2 hadj.symm
    · exact G.loopless.irrefl _ hadj
  have hsub : ({x, y, z} : Set V) ⊆ S := by
    intro w hw; rcases hw with rfl | rfl | rfl; exact hx; exact hy; exact hz
  have hcard3 : ({x, y, z} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]),
        Set.ncard_insert_of_notMem (by simp [hyz]), Set.ncard_singleton]
  have hle := hα2 _ hsub hind
  omega

-- Helper: permuting a proper coloring ψ0 to match γ on {w1, w2} ∪ range r
private lemma perm_match_W4_p3 {V : Type} {G : SimpleGraph V} {S A : Set V}
    {w1 w2 : V} {r : Fin 4 → V} {a1 : Fin 6}
    {ψ0 : V → Fin 6} (hprop : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → ψ0 x ≠ ψ0 y)
    (hw1 : ψ0 w1 = a1) (hw2 : ψ0 w2 = a1) (hr_ne : ∀ i : Fin 4, ψ0 (r i) ≠ a1)
    {γ : Option (Fin 4) → Fin 6} (hγ_none : ∀ i : Fin 4, γ (some i) ≠ γ none)
    (heq_iff : ∀ i j : Fin 4, ψ0 (r i) = ψ0 (r j) ↔ γ (some i) = γ (some j)) :
    ∃ ψ : V → Fin 6,
      (∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → ψ x ≠ ψ y) ∧
      ψ w1 = γ none ∧ ψ w2 = γ none ∧ ∀ i : Fin 4, ψ (r i) = γ (some i) := by
  let img : Finset (Fin 6) := insert a1 (Finset.univ.image fun i : Fin 4 => ψ0 (r i))
  let f : Fin 6 → Fin 6 := fun c =>
    if c = a1 then γ none
    else if h : ∃ i : Fin 4, ψ0 (r i) = c then γ (some h.choose)
    else c
  have hf_a1 : f a1 = γ none := by simp [f]
  have hf_r : ∀ i : Fin 4, f (ψ0 (r i)) = γ (some i) := by
    intro i
    have hex : ∃ j : Fin 4, ψ0 (r j) = ψ0 (r i) := ⟨i, rfl⟩
    simp only [f, if_neg (hr_ne i), dif_pos hex]
    exact (heq_iff hex.choose i).mp hex.choose_spec
  have hinj : Set.InjOn f ↑img := by
    intro x hx y hy hxy
    simp only [img, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range] at hx hy
    rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩
    · rfl
    · rw [hf_a1, hf_r j] at hxy; exact (hγ_none j hxy.symm).elim
    · rw [hf_r i, hf_a1] at hxy; exact (hγ_none i hxy).elim
    · rw [hf_r i, hf_r j] at hxy; exact (heq_iff i j).mpr hxy
  obtain ⟨σ, hσ⟩ := exists_perm_of_injOn img f hinj
  refine ⟨fun v => σ (ψ0 v), perm_proper hprop σ, ?_, ?_, ?_⟩
  · dsimp only; rw [hw1, hσ a1 (Finset.mem_insert_self ..), hf_a1]
  · dsimp only; rw [hw2, hσ a1 (Finset.mem_insert_self ..), hf_a1]
  · intro i; dsimp only
    rw [hσ (ψ0 (r i)) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))), hf_r i]

private lemma case_W4_p3 {V : Type} [Fintype V] {G : SimpleGraph V}
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V →
      ∀ B : W → Set V, (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i, (G.induce (B i)).Connected) →
      (∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) →
      H.Colorable 6)
    {S A B U : Set V} (hsep : Separation G S A B) (hS_card : S.ncard = 6)
    (hU_sub : U ⊆ S) (hα2 : ∀ I : Set V, I ⊆ S → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.ncard ≤ 2)
    {u1 u2 w1 w2 a b : V}
    (hU_eq : U = {u1, u2}) (hu12 : u1 ≠ u2) (hU_ind : ¬ G.Adj u1 u2)
    (hW_eq : S \ U = {w1, w2, a, b})
    (hw12 : w1 ≠ w2) (hw1a : w1 ≠ a) (hw1b : w1 ≠ b) (hw2a : w2 ≠ a) (hw2b : w2 ≠ b) (hab_ne : a ≠ b)
    {φ : V → Fin 6} {cU a1 a2 a3 : Fin 6}
    (hcU_a1 : cU ≠ a1) (hcU_a2 : cU ≠ a2) (hcU_a3 : cU ≠ a3)
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (hprop : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ x ≠ φ y)
    (hmono : ∀ u ∈ U, φ u = cU)
    (hφw1 : φ w1 = a1) (hφw2 : φ w2 = a1) (hφa : φ a = a2) (hφb : φ b = a3)
    (hmax : ∀ φ' : V → Fin 6, (∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ' x ≠ φ' y) →
      (∃ c', ∀ u ∈ U, φ' u = c') → (φ' '' (S \ U)).ncard ≤ (φ '' (S \ U)).ncard) :
    G.Colorable 6 := by
  have hu1_U : u1 ∈ U := by rw [hU_eq]; simp
  have hu2_U : u2 ∈ U := by rw [hU_eq]; simp
  have hu1_S : u1 ∈ S := hU_sub hu1_U
  have hu2_S : u2 ∈ S := hU_sub hu2_U
  have hw1_W : w1 ∈ S \ U := by rw [hW_eq]; simp
  have hw2_W : w2 ∈ S \ U := by rw [hW_eq]; simp
  have ha_W : a ∈ S \ U := by rw [hW_eq]; simp
  have hb_W : b ∈ S \ U := by rw [hW_eq]; simp
  have hS_cases : ∀ s ∈ S, s = u1 ∨ s = u2 ∨ s = w1 ∨ s = w2 ∨ s = a ∨ s = b := by
    intro s hs
    by_cases hsU : s ∈ U
    · rw [hU_eq] at hsU; rcases hsU with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
    · have hsW : s ∈ S \ U := ⟨hs, hsU⟩
      rw [hW_eq] at hsW
      rcases hsW with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hφu1 : φ u1 = cU := hmono u1 hu1_U
  have hφu2 : φ u2 = cU := hmono u2 hu2_U
  have hw12_nadj : ¬ G.Adj w1 w2 := fun h => hprop w1 (Or.inr hw1_W.1) w2 (Or.inr hw2_W.1) h (hφw1.trans hφw2.symm)
  -- Pick two distinct auxiliary colors f1, f2 ∉ {cU, a1, a2, a3}
  have hcard4 : ({cU, a1, a2, a3} : Finset (Fin 6)).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  obtain ⟨f1, f2, hf12, hf1, hf2⟩ := exists_unused_color2 ({cU, a1, a2, a3} : Finset (Fin 6)) hcard4
  have hf1_cU : f1 ≠ cU := fun h => hf1 (by simp [h])
  have hf1_a1 : f1 ≠ a1 := fun h => hf1 (by simp [h])
  have hf1_a2 : f1 ≠ a2 := fun h => hf1 (by simp [h])
  have hf1_a3 : f1 ≠ a3 := fun h => hf1 (by simp [h])
  have hf2_cU : f2 ≠ cU := fun h => hf2 (by simp [h])
  have hf2_a1 : f2 ≠ a1 := fun h => hf2 (by simp [h])
  have hf2_a2 : f2 ≠ a2 := fun h => hf2 (by simp [h])
  have hf2_a3 : f2 ≠ a3 := fun h => hf2 (by simp [h])
  have hf1_notS : f1 ∉ φ '' S := by
    rintro ⟨s, hs, hsc⟩
    rcases hS_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf1_cU (hsc.symm.trans hφu1)
    · exact hf1_cU (hsc.symm.trans hφu2)
    · exact hf1_a1 (hsc.symm.trans hφw1)
    · exact hf1_a1 (hsc.symm.trans hφw2)
    · exact hf1_a2 (hsc.symm.trans hφa)
    · exact hf1_a3 (hsc.symm.trans hφb)
  -- XP = (a1, f1)-component containing w1 and w2!
  let XP := kempeComp G (A ∪ S) φ a1 f1 w1
  have hw1_XP : w1 ∈ XP := mem_kempeComp_self (Or.inr hw1_W.1) (Or.inl hφw1)
  have hw2_XP : w2 ∈ XP :=
    extremal_kempe_connected hU_sub hprop hmono hmax hcU_a1.symm hf1_notS hw1_W hw2_W hφw1 hφw2
  have hXP_sub : XP ⊆ A ∪ S := kempeComp_subset
  have hXP_conn : (G.induce XP).Connected := kempeComp_connected (Or.inr hw1_W.1) (Or.inl hφw1)
  -- Every z ∈ S \ {w1, w2} is adjacent to w1 or w2 (hence sees XP)!
  have hXP_sees : ∀ z ∈ S, z ≠ w1 → z ≠ w2 → ∃ x ∈ XP, G.Adj x z := fun z hz hzw1 hzw2 => by
    rcases adj_of_three_in_S hα2 hw1_W.1 hw2_W.1 hz hw12 hzw1.symm hzw2.symm hw12_nadj with h | h
    · exact ⟨w1, hw1_XP, h⟩
    · exact ⟨w2, hw2_XP, h⟩
  have hU_ne_W : ∀ u ∈ U, ∀ w ∈ S \ U, u ≠ w := fun u hu w hw h => hw.2 (h ▸ hu)
  -- Split on whether u1, u2 lie in a single (cU, f2)-component!
  by_cases hU_reach : KempeReach G (A ∪ S) φ cU f2 u1 u2
  · -- SUBCASE 4a: u1 and u2 lie in a single (cU, f2)-component XU!
    let XU := kempeComp G (A ∪ S) φ cU f2 u1
    have hu1_XU : u1 ∈ XU := mem_kempeComp_self (Or.inr hu1_S) (Or.inl hφu1)
    have hu2_XU : u2 ∈ XU := hU_reach
    have hXU_sub : XU ⊆ A ∪ S := kempeComp_subset
    have hXU_conn : (G.induce XU).Connected := kempeComp_connected (Or.inr hu1_S) (Or.inl hφu1)
    have hXU_sees : ∀ z ∈ S, z ≠ u1 → z ≠ u2 → ∃ y ∈ XU, G.Adj y z := fun z hz hzu1 hzu2 => by
      rcases adj_of_three_in_S hα2 hu1_S hu2_S hz hu12 hzu1.symm hzu2.symm hU_ind with h | h
      · exact ⟨u1, hu1_XU, h⟩
      · exact ⟨u2, hu2_XU, h⟩
    have hXP_XU_disj : Disjoint XP XU := Set.disjoint_left.mpr fun v hv1 hv2 => by
      rcases kempeComp_color hv1 with h1 | h1 <;> rcases kempeComp_color hv2 with h2 | h2
      · exact hcU_a1 (h2.symm.trans h1)
      · exact hf2_a1 (h2.symm.trans h1)
      · exact hf1_cU (h1.symm.trans h2)
      · exact hf12 (h1.symm.trans h2)
    have hXP_XU_adj : ∃ x ∈ XP, ∃ y ∈ XU, G.Adj x y := by
      obtain ⟨y, hy, hadj⟩ := hXU_sees w1 hw1_W.1 (hU_ne_W u1 hu1_U w1 hw1_W).symm (hU_ne_W u2 hu2_U w1 hw1_W).symm
      exact ⟨w1, hw1_XP, y, hy, hadj.symm⟩
    have hXP_a_adj : ∃ x ∈ XP, G.Adj x a := hXP_sees a ha_W.1 hw1a.symm hw2a.symm
    have hXP_b_adj : ∃ x ∈ XP, G.Adj x b := hXP_sees b hb_W.1 hw1b.symm hw2b.symm
    have hXU_a_adj : ∃ y ∈ XU, G.Adj y a :=
      hXU_sees a ha_W.1 (hU_ne_W u1 hu1_U a ha_W).symm (hU_ne_W u2 hu2_U a ha_W).symm
    have hXU_b_adj : ∃ y ∈ XU, G.Adj y b :=
      hXU_sees b hb_W.1 (hU_ne_W u1 hu1_U b hb_W).symm (hU_ne_W u2 hu2_U b hb_W).symm
    -- Split on G.Adj a b ∨ ¬ KempeReach (a2, a3) a b vs ¬ G.Adj a b ∧ KempeReach (a2, a3) a b
    by_cases hab_case : G.Adj a b ∨ ¬ KempeReach G (A ∪ S) φ a2 a3 a b
    · -- Subcase 4a-i: Model M = ![XP, XU, {a}, {b}] on Fin 4!
      let M : Fin 4 → Set V := ![XP, XU, {a}, {b}]
      refine gluing_of_faithful small hsep M (by rw [Fintype.card_fin, hS_card]; omega) ?_ ?_ ?_ ?_ ?_
      · intro i; fin_cases i
        · exact hXP_sub
        · exact hXU_sub
        · exact Set.singleton_subset_iff.mpr (Or.inr ha_W.1)
        · exact Set.singleton_subset_iff.mpr (Or.inr hb_W.1)
      · intro i j hij
        have ha_not_XP : a ∉ XP := fun h => by
          rcases kempeComp_color h with hc | hc; exact ha12 (hc.symm.trans hφa); exact hf1_a2 (hc.symm.trans hφa)
        have hb_not_XP : b ∉ XP := fun h => by
          rcases kempeComp_color h with hc | hc; exact ha13 (hc.symm.trans hφb); exact hf1_a3 (hc.symm.trans hφb)
        have ha_not_XU : a ∉ XU := fun h => by
          rcases kempeComp_color h with hc | hc; exact hcU_a2 (hc.symm.trans hφa); exact hf2_a2 (hc.symm.trans hφa)
        have hb_not_XU : b ∉ XU := fun h => by
          rcases kempeComp_color h with hc | hc; exact hcU_a3 (hc.symm.trans hφb); exact hf2_a3 (hc.symm.trans hφb)
        fin_cases i <;> fin_cases j <;> dsimp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        all_goals first | exact (hij rfl).elim | exact hXP_XU_disj | exact hXP_XU_disj.symm |
          exact Set.disjoint_singleton_right.mpr ha_not_XP | exact Set.disjoint_singleton_left.mpr ha_not_XP |
          exact Set.disjoint_singleton_right.mpr hb_not_XP | exact Set.disjoint_singleton_left.mpr hb_not_XP |
          exact Set.disjoint_singleton_right.mpr ha_not_XU | exact Set.disjoint_singleton_left.mpr ha_not_XU |
          exact Set.disjoint_singleton_right.mpr hb_not_XU | exact Set.disjoint_singleton_left.mpr hb_not_XU |
          exact Set.disjoint_singleton.mpr hab_ne | exact Set.disjoint_singleton.mpr hab_ne.symm
      · intro i; fin_cases i
        · exact hXP_conn
        · exact hXU_conn
        · exact OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.singleton_conn G a
        · exact OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.singleton_conn G b
      · intro s hs
        rcases hS_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, hu1_XU⟩
        · exact ⟨1, hu2_XU⟩
        · exact ⟨0, hw1_XP⟩
        · exact ⟨0, hw2_XP⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · intro γ hγ_prop
        have hγ01 : γ 0 ≠ γ 1 := hγ_prop 0 1 (by decide) hXP_XU_adj
        have hγ02 : γ 0 ≠ γ 2 := hγ_prop 0 2 (by decide) (let ⟨x, hx, e⟩ := hXP_a_adj; ⟨x, hx, a, rfl, e⟩)
        have hγ03 : γ 0 ≠ γ 3 := hγ_prop 0 3 (by decide) (let ⟨x, hx, e⟩ := hXP_b_adj; ⟨x, hx, b, rfl, e⟩)
        have hγ12 : γ 1 ≠ γ 2 := hγ_prop 1 2 (by decide) (let ⟨y, hy, e⟩ := hXU_a_adj; ⟨y, hy, a, rfl, e⟩)
        have hγ13 : γ 1 ≠ γ 3 := hγ_prop 1 3 (by decide) (let ⟨y, hy, e⟩ := hXU_b_adj; ⟨y, hy, b, rfl, e⟩)
        have hagree_helper : ∀ (ψ : V → Fin 6),
            ψ w1 = γ 0 → ψ w2 = γ 0 → ψ u1 = γ 1 → ψ u2 = γ 1 → ψ a = γ 2 → ψ b = γ 3 →
            ∀ i : Fin 4, ∀ s ∈ S, s ∈ M i → ψ s = γ i := by
          intro ψ h1 h2 h3 h4 h5 h6 i s hs hsi
          fin_cases i
          · change s ∈ XP at hsi
            rcases hS_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl
            · rcases kempeComp_color hsi with hc | hc; exact (hcU_a1 (hφu1.symm.trans hc)).elim; exact (hf1_cU (hc.symm.trans hφu1)).elim
            · rcases kempeComp_color hsi with hc | hc; exact (hcU_a1 (hφu2.symm.trans hc)).elim; exact (hf1_cU (hc.symm.trans hφu2)).elim
            · exact h1
            · exact h2
            · rcases kempeComp_color hsi with hc | hc; exact (ha12 (hc.symm.trans hφa)).elim; exact (hf1_a2 (hc.symm.trans hφa)).elim
            · rcases kempeComp_color hsi with hc | hc; exact (ha13 (hc.symm.trans hφb)).elim; exact (hf1_a3 (hc.symm.trans hφb)).elim
          · change s ∈ XU at hsi
            rcases hS_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl
            · exact h3
            · exact h4
            · rcases kempeComp_color hsi with hc | hc; exact (hcU_a1 (hc.symm.trans hφw1)).elim; exact (hf2_a1 (hc.symm.trans hφw1)).elim
            · rcases kempeComp_color hsi with hc | hc; exact (hcU_a1 (hc.symm.trans hφw2)).elim; exact (hf2_a1 (hc.symm.trans hφw2)).elim
            · rcases kempeComp_color hsi with hc | hc; exact (hcU_a2 (hc.symm.trans hφa)).elim; exact (hf2_a2 (hc.symm.trans hφa)).elim
            · rcases kempeComp_color hsi with hc | hc; exact (hcU_a3 (hc.symm.trans hφb)).elim; exact (hf2_a3 (hc.symm.trans hφb)).elim
          · change s = a at hsi; subst hsi; exact h5
          · change s = b at hsi; subst hsi; exact h6
        by_cases hγ23 : γ 2 = γ 3
        · -- Swap (a2, a3) on (a2, a3)-component of a (which avoids b!)
          have hnr_ab : ¬ KempeReach G (A ∪ S) φ a2 a3 a b :=
            hab_case.resolve_left fun hadj => hγ_prop 2 3 (by decide) ⟨a, rfl, b, rfl, hadj⟩ hγ23
          let Ka := kempeComp G (A ∪ S) φ a2 a3 a
          let φ1 : V → Fin 6 := fun v => if v ∈ Ka then swapColor a2 a3 (φ v) else φ v
          have hprop1 : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ1 x ≠ φ1 y :=
            swap_on_kempeComp_proper hprop a2 a3 a
          have ha_Ka : a ∈ Ka := mem_kempeComp_self (Or.inr ha_W.1) (Or.inl hφa)
          have hb_nKa : b ∉ Ka := hnr_ab
          have hnot_Ka : ∀ v : V, φ v ≠ a2 → φ v ≠ a3 → v ∉ Ka := fun v h2 h3 hvK => by
            rcases kempeComp_color hvK with h | h; exact h2 h; exact h3 h
          let map3 : Fin 6 → Fin 6 := fun c => if c = a1 then γ 0 else if c = cU then γ 1 else γ 2
          have hinj : Set.InjOn map3 ↑({a1, cU, a3} : Finset (Fin 6)) := by
            intro x hx y hy hxy
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
              simp only [map3, ↓reduceIte, hcU_a1, ha13.symm, hcU_a3.symm] at hxy
            all_goals first | rfl | exact (hγ01 hxy).elim | exact (hγ01 hxy.symm).elim |
              exact (hγ02 hxy).elim | exact (hγ02 hxy.symm).elim |
              exact (hγ12 hxy).elim | exact (hγ12 hxy.symm).elim
          obtain ⟨σ, hσ⟩ := exists_perm_of_injOn ({a1, cU, a3} : Finset (Fin 6)) map3 hinj
          have hσ_a1 : σ a1 = γ 0 := by simpa [map3] using hσ a1 (by simp)
          have hσ_cU : σ cU = γ 1 := by simpa [map3, hcU_a1] using hσ cU (by simp)
          have hσ_a3 : σ a3 = γ 2 := by simpa [map3, ha13.symm, hcU_a3.symm] using hσ a3 (by simp)
          refine ⟨fun v => σ (φ1 v), perm_proper hprop1 σ, hagree_helper _ ?_ ?_ ?_ ?_ ?_ ?_⟩
          · simp [φ1, if_neg (hnot_Ka w1 (hφw1.symm ▸ ha12) (hφw1.symm ▸ ha13)), hφw1, hσ_a1]
          · simp [φ1, if_neg (hnot_Ka w2 (hφw2.symm ▸ ha12) (hφw2.symm ▸ ha13)), hφw2, hσ_a1]
          · simp [φ1, if_neg (hnot_Ka u1 (hφu1.symm ▸ hcU_a2) (hφu1.symm ▸ hcU_a3)), hφu1, hσ_cU]
          · simp [φ1, if_neg (hnot_Ka u2 (hφu2.symm ▸ hcU_a2) (hφu2.symm ▸ hcU_a3)), hφu2, hσ_cU]
          · simp [φ1, if_pos ha_Ka, hφa, swapColor_self_left, hσ_a3]
          · simp [φ1, if_neg hb_nKa, hφb, hσ_a3, hγ23]
        · -- All 4 γ-colors are pairwise distinct -> permute φ directly!
          let map4 : Fin 6 → Fin 6 := fun c =>
            if c = a1 then γ 0 else if c = cU then γ 1 else if c = a2 then γ 2 else γ 3
          have hinj : Set.InjOn map4 ↑({a1, cU, a2, a3} : Finset (Fin 6)) := by
            intro x hx y hy hxy
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
              simp only [map4, ↓reduceIte, hcU_a1, ha12.symm, hcU_a2.symm, ha13.symm, hcU_a3.symm, ha23.symm] at hxy
            all_goals first | rfl | exact (hγ01 hxy).elim | exact (hγ01 hxy.symm).elim |
              exact (hγ02 hxy).elim | exact (hγ02 hxy.symm).elim |
              exact (hγ03 hxy).elim | exact (hγ03 hxy.symm).elim |
              exact (hγ12 hxy).elim | exact (hγ12 hxy.symm).elim |
              exact (hγ13 hxy).elim | exact (hγ13 hxy.symm).elim |
              exact (hγ23 hxy).elim | exact (hγ23 hxy.symm).elim
          obtain ⟨σ, hσ⟩ := exists_perm_of_injOn ({a1, cU, a2, a3} : Finset (Fin 6)) map4 hinj
          have hσ_a1 : σ a1 = γ 0 := by simpa [map4] using hσ a1 (by simp)
          have hσ_cU : σ cU = γ 1 := by simpa [map4, hcU_a1] using hσ cU (by simp)
          have hσ_a2 : σ a2 = γ 2 := by simpa [map4, ha12.symm, hcU_a2.symm] using hσ a2 (by simp)
          have hσ_a3 : σ a3 = γ 3 := by simpa [map4, ha13.symm, hcU_a3.symm, ha23.symm] using hσ a3 (by simp)
          refine ⟨fun v => σ (φ v), perm_proper hprop σ, hagree_helper _ ?_ ?_ ?_ ?_ ?_ ?_⟩
          · rw [hφw1, hσ_a1]
          · rw [hφw2, hσ_a1]
          · rw [hφu1, hσ_cU]
          · rw [hφu2, hσ_cU]
          · rw [hφa, hσ_a2]
          · rw [hφb, hσ_a3]
    · -- Subcase 4a-ii: ¬ G.Adj a b ∧ KempeReach G (A ∪ S) φ a2 a3 a b -> K4 model ![XP, XU, Xa, {b}]!
      push Not at hab_case
      obtain ⟨_, ⟨ha_tc, hb_tc, ⟨w_raw⟩⟩⟩ := hab_case
      let P := w_raw.toPath
      let Xa : Set V := {v : V | v ≠ b ∧ ∃ h, (⟨v, h⟩ : {z : V // z ∈ A ∪ S ∧ (φ z = a2 ∨ φ z = a3)}) ∈ P.1.support}
      have ha_Xa : a ∈ Xa := ⟨hab_ne, ha_tc, P.1.start_mem_support⟩
      have hXa_sub : Xa ⊆ A ∪ S := fun _ ⟨_, h, _⟩ => h.1
      have hXa_col : ∀ v ∈ Xa, φ v = a2 ∨ φ v = a3 := fun _ ⟨_, h, _⟩ => h.2
      have hXa_conn : (G.induce Xa).Connected := by
        refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨a, ha_Xa⟩, ?_⟩
        rintro ⟨v, hv_ne, hv_tc, hv_mem⟩
        have hreach := path_avoid_end_reachable P.1 P.2 hv_mem (fun h => hv_ne (congrArg Subtype.val h))
        let inc : (twoColorGraph G (A ∪ S) φ a2 a3).induce
              {z | z ∈ P.1.support ∧ z ≠ ⟨b, hb_tc⟩} →g G.induce Xa :=
          ⟨fun z => ⟨z.1.1, fun h => z.2.2 (Subtype.ext h), z.1.2, z.2.1⟩, fun {_ _} e => e⟩
        exact hreach.map inc
      have hXa_adj_b : ∃ x ∈ Xa, G.Adj x b := by
        have hstep : ∀ {u v : {z : V // z ∈ A ∪ S ∧ (φ z = a2 ∨ φ z = a3)}}
            (p : (twoColorGraph G (A ∪ S) φ a2 a3).Walk u v),
            u.1 ≠ v.1 → ∃ z ∈ p.support, z.1 ≠ u.1 ∧ G.Adj u.1 z.1 := by
          intro u v p huv
          cases p with
          | nil => exact (huv rfl).elim
          | @cons _ z _ edge tail =>
            exact ⟨z, List.mem_cons_of_mem _ tail.start_mem_support, (induce_adj.mp edge).ne.symm, induce_adj.mp edge⟩
        obtain ⟨z, hz_mem, hz_ne, hadj⟩ := hstep P.1.reverse hab_ne.symm
        exact ⟨z.1, ⟨hz_ne, z.2, List.mem_reverse.mp (Walk.support_reverse P.1 ▸ hz_mem)⟩, hadj.symm⟩
      let M : Fin 4 → Set V := ![XP, XU, Xa, {b}]
      refine gluing_of_faithful small hsep M (by rw [Fintype.card_fin, hS_card]; omega) ?_ ?_ ?_ ?_ ?_
      · intro i; fin_cases i
        · exact hXP_sub
        · exact hXU_sub
        · exact hXa_sub
        · exact Set.singleton_subset_iff.mpr (Or.inr hb_W.1)
      · intro i j hij
        have hXP_Xa_disj : Disjoint XP Xa := Set.disjoint_left.mpr fun v hv1 hv2 => by
          rcases kempeComp_color hv1 with h1 | h1 <;> rcases hXa_col v hv2 with h2 | h2
          · exact ha12 (h1.symm.trans h2)
          · exact ha13 (h1.symm.trans h2)
          · exact hf1_a2 (h1.symm.trans h2)
          · exact hf1_a3 (h1.symm.trans h2)
        have hXU_Xa_disj : Disjoint XU Xa := Set.disjoint_left.mpr fun v hv1 hv2 => by
          rcases kempeComp_color hv1 with h1 | h1 <;> rcases hXa_col v hv2 with h2 | h2
          · exact hcU_a2 (h1.symm.trans h2)
          · exact hcU_a3 (h1.symm.trans h2)
          · exact hf2_a2 (h1.symm.trans h2)
          · exact hf2_a3 (h1.symm.trans h2)
        have hb_not_XP : b ∉ XP := fun h => by
          rcases kempeComp_color h with hc | hc; exact ha13 (hc.symm.trans hφb); exact hf1_a3 (hc.symm.trans hφb)
        have hb_not_XU : b ∉ XU := fun h => by
          rcases kempeComp_color h with hc | hc; exact hcU_a3 (hc.symm.trans hφb); exact hf2_a3 (hc.symm.trans hφb)
        have hb_not_Xa : b ∉ Xa := fun h => h.1 rfl
        fin_cases i <;> fin_cases j <;> dsimp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        all_goals first | exact (hij rfl).elim | exact hXP_XU_disj | exact hXP_XU_disj.symm |
          exact hXP_Xa_disj | exact hXP_Xa_disj.symm | exact hXU_Xa_disj | exact hXU_Xa_disj.symm |
          exact Set.disjoint_singleton_right.mpr hb_not_XP | exact Set.disjoint_singleton_left.mpr hb_not_XP |
          exact Set.disjoint_singleton_right.mpr hb_not_XU | exact Set.disjoint_singleton_left.mpr hb_not_XU |
          exact Set.disjoint_singleton_right.mpr hb_not_Xa | exact Set.disjoint_singleton_left.mpr hb_not_Xa
      · intro i; fin_cases i
        · exact hXP_conn
        · exact hXU_conn
        · exact hXa_conn
        · exact OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.singleton_conn G b
      · intro s hs
        rcases hS_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, hu1_XU⟩
        · exact ⟨1, hu2_XU⟩
        · exact ⟨0, hw1_XP⟩
        · exact ⟨0, hw2_XP⟩
        · exact ⟨2, ha_Xa⟩
        · exact ⟨3, rfl⟩
      · intro γ hγ_prop
        have hγ01 : γ 0 ≠ γ 1 := hγ_prop 0 1 (by decide) hXP_XU_adj
        have hγ02 : γ 0 ≠ γ 2 := hγ_prop 0 2 (by decide) (let ⟨x, hx, e⟩ := hXP_a_adj; ⟨x, hx, a, ha_Xa, e⟩)
        have hγ03 : γ 0 ≠ γ 3 := hγ_prop 0 3 (by decide) (let ⟨x, hx, e⟩ := hXP_b_adj; ⟨x, hx, b, rfl, e⟩)
        have hγ12 : γ 1 ≠ γ 2 := hγ_prop 1 2 (by decide) (let ⟨y, hy, e⟩ := hXU_a_adj; ⟨y, hy, a, ha_Xa, e⟩)
        have hγ13 : γ 1 ≠ γ 3 := hγ_prop 1 3 (by decide) (let ⟨y, hy, e⟩ := hXU_b_adj; ⟨y, hy, b, rfl, e⟩)
        have hγ23 : γ 2 ≠ γ 3 := hγ_prop 2 3 (by decide) (let ⟨x, hx, e⟩ := hXa_adj_b; ⟨x, hx, b, rfl, e⟩)
        let map4 : Fin 6 → Fin 6 := fun c =>
          if c = a1 then γ 0 else if c = cU then γ 1 else if c = a2 then γ 2 else γ 3
        have hinj : Set.InjOn map4 ↑({a1, cU, a2, a3} : Finset (Fin 6)) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
            simp only [map4, ↓reduceIte, hcU_a1, ha12.symm, hcU_a2.symm, ha13.symm, hcU_a3.symm, ha23.symm] at hxy
          all_goals first | rfl | exact (hγ01 hxy).elim | exact (hγ01 hxy.symm).elim |
            exact (hγ02 hxy).elim | exact (hγ02 hxy.symm).elim |
            exact (hγ03 hxy).elim | exact (hγ03 hxy.symm).elim |
            exact (hγ12 hxy).elim | exact (hγ12 hxy.symm).elim |
            exact (hγ13 hxy).elim | exact (hγ13 hxy.symm).elim |
            exact (hγ23 hxy).elim | exact (hγ23 hxy.symm).elim
        obtain ⟨σ, hσ⟩ := exists_perm_of_injOn ({a1, cU, a2, a3} : Finset (Fin 6)) map4 hinj
        have hσ_a1 : σ a1 = γ 0 := by simpa [map4] using hσ a1 (by simp)
        have hσ_cU : σ cU = γ 1 := by simpa [map4, hcU_a1] using hσ cU (by simp)
        have hσ_a2 : σ a2 = γ 2 := by simpa [map4, ha12.symm, hcU_a2.symm] using hσ a2 (by simp)
        have hσ_a3 : σ a3 = γ 3 := by simpa [map4, ha13.symm, hcU_a3.symm, ha23.symm] using hσ a3 (by simp)
        refine ⟨fun v => σ (φ v), perm_proper hprop σ, fun i s hs hsi => ?_⟩
        fin_cases i
        · change s ∈ XP at hsi; change σ (φ s) = γ 0
          rcases hS_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl
          · rcases kempeComp_color hsi with hc | hc; exact (hcU_a1 (hφu1.symm.trans hc)).elim; exact (hf1_cU (hc.symm.trans hφu1)).elim
          · rcases kempeComp_color hsi with hc | hc; exact (hcU_a1 (hφu2.symm.trans hc)).elim; exact (hf1_cU (hc.symm.trans hφu2)).elim
          · rw [hφw1, hσ_a1]
          · rw [hφw2, hσ_a1]
          · rcases kempeComp_color hsi with hc | hc; exact (ha12 (hc.symm.trans hφa)).elim; exact (hf1_a2 (hc.symm.trans hφa)).elim
          · rcases kempeComp_color hsi with hc | hc; exact (ha13 (hc.symm.trans hφb)).elim; exact (hf1_a3 (hc.symm.trans hφb)).elim
        · change s ∈ XU at hsi; change σ (φ s) = γ 1
          rcases hS_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hφu1, hσ_cU]
          · rw [hφu2, hσ_cU]
          · rcases kempeComp_color hsi with hc | hc; exact (hcU_a1 (hc.symm.trans hφw1)).elim; exact (hf2_a1 (hc.symm.trans hφw1)).elim
          · rcases kempeComp_color hsi with hc | hc; exact (hcU_a1 (hc.symm.trans hφw2)).elim; exact (hf2_a1 (hc.symm.trans hφw2)).elim
          · rcases kempeComp_color hsi with hc | hc; exact (hcU_a2 (hc.symm.trans hφa)).elim; exact (hf2_a2 (hc.symm.trans hφa)).elim
          · rcases kempeComp_color hsi with hc | hc; exact (hcU_a3 (hc.symm.trans hφb)).elim; exact (hf2_a3 (hc.symm.trans hφb)).elim
        · change s ∈ Xa at hsi; change σ (φ s) = γ 2
          rcases hS_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl
          · rcases hXa_col s hsi with hc | hc; exact (hcU_a2 (hφu1.symm.trans hc)).elim; exact (hcU_a3 (hφu1.symm.trans hc)).elim
          · rcases hXa_col s hsi with hc | hc; exact (hcU_a2 (hφu2.symm.trans hc)).elim; exact (hcU_a3 (hφu2.symm.trans hc)).elim
          · rcases hXa_col s hsi with hc | hc; exact (ha12 (hφw1.symm.trans hc)).elim; exact (ha13 (hφw1.symm.trans hc)).elim
          · rcases hXa_col s hsi with hc | hc; exact (ha12 (hφw2.symm.trans hc)).elim; exact (ha13 (hφw2.symm.trans hc)).elim
          · rw [hφa, hσ_a2]
          · exact (hsi.1 rfl).elim
        · change s = b at hsi; change σ (φ s) = γ 3; subst hsi; rw [hφb, hσ_a3]
  · -- SUBCASE 4b: ¬ KempeReach G (A ∪ S) φ cU f2 u1 u2 -> 4-root triangle-free Kempe routing!
    let Ku1 := kempeComp G (A ∪ S) φ cU f2 u1
    let φ1 : V → Fin 6 := fun v => if v ∈ Ku1 then swapColor cU f2 (φ v) else φ v
    have hprop1 : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ1 x ≠ φ1 y :=
      swap_on_kempeComp_proper hprop cU f2 u1
    have hu1_K : u1 ∈ Ku1 := mem_kempeComp_self (Or.inr hu1_S) (Or.inl hφu1)
    have hu2_nK : u2 ∉ Ku1 := hU_reach
    have hnot_Ku1 : ∀ v : V, φ v ≠ cU → φ v ≠ f2 → v ∉ Ku1 := fun v h1 h2 hvK => by
      rcases kempeComp_color hvK with h | h; exact h1 h; exact h2 h
    have hφ1_XP : ∀ v ∈ XP, φ1 v = φ v := fun v hv => by
      have hv_nK : v ∉ Ku1 := hnot_Ku1 v
        (fun h => by rcases kempeComp_color hv with hc | hc; exact hcU_a1 (h.symm.trans hc); exact hf1_cU (hc.symm.trans h))
        (fun h => by rcases kempeComp_color hv with hc | hc; exact hf2_a1 (h.symm.trans hc); exact hf12 (hc.symm.trans h))
      simp only [φ1, if_neg hv_nK]
    let r : Fin 4 → V := ![u1, u2, a, b]
    let col4 : Fin 4 → Fin 6 := ![f2, cU, a2, a3]
    have hcol4_inj : Function.Injective col4 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [col4] at hij
      all_goals first | rfl | exact (hf2_cU hij).elim | exact (hf2_cU hij.symm).elim |
        exact (hf2_a2 hij).elim | exact (hf2_a2 hij.symm).elim |
        exact (hf2_a3 hij).elim | exact (hf2_a3 hij.symm).elim |
        exact (hcU_a2 hij).elim | exact (hcU_a2 hij.symm).elim |
        exact (hcU_a3 hij).elim | exact (hcU_a3 hij.symm).elim |
        exact (ha23 hij).elim | exact (ha23 hij.symm).elim
    have hcol4_ne_a1 : ∀ i : Fin 4, col4 i ≠ a1 := fun i => by
      fin_cases i; exact hf2_a1; exact hcU_a1; exact ha12.symm; exact ha13.symm
    have hcol4_ne_f1 : ∀ i : Fin 4, col4 i ≠ f1 := fun i => by
      fin_cases i; exact hf12.symm; exact hf1_cU.symm; exact hf1_a2.symm; exact hf1_a3.symm
    have hr_S : ∀ i : Fin 4, r i ∈ S := fun i => by
      fin_cases i; exact hu1_S; exact hu2_S; exact ha_W.1; exact hb_W.1
    have hr_inj : Function.Injective r := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [r] at hij
      all_goals first | rfl | exact (hu12 hij).elim | exact (hu12 hij.symm).elim |
        exact (hU_ne_W u1 hu1_U a ha_W hij).elim | exact (hU_ne_W u1 hu1_U a ha_W hij.symm).elim |
        exact (hU_ne_W u1 hu1_U b hb_W hij).elim | exact (hU_ne_W u1 hu1_U b hb_W hij.symm).elim |
        exact (hU_ne_W u2 hu2_U a ha_W hij).elim | exact (hU_ne_W u2 hu2_U a ha_W hij.symm).elim |
        exact (hU_ne_W u2 hu2_U b hb_W hij).elim | exact (hU_ne_W u2 hu2_U b hb_W hij.symm).elim |
        exact (hab_ne hij).elim | exact (hab_ne hij.symm).elim
    have hr_col : ∀ i : Fin 4, φ1 (r i) = col4 i := fun i => by
      fin_cases i
      · simp [r, col4, φ1, if_pos hu1_K, hφu1, swapColor_self_left]
      · simp [r, col4, φ1, if_neg hu2_nK, hφu2]
      · simp [r, col4, φ1, if_neg (hnot_Ku1 a (hφa.symm ▸ hcU_a2.symm) (hφa.symm ▸ hf2_a2.symm)), hφa]
      · simp [r, col4, φ1, if_neg (hnot_Ku1 b (hφb.symm ▸ hcU_a3.symm) (hφb.symm ▸ hf2_a3.symm)), hφb]
    have hφ1_w1 : φ1 w1 = a1 := (hφ1_XP w1 hw1_XP).trans hφw1
    have hφ1_w2 : φ1 w2 = a1 := (hφ1_XP w2 hw2_XP).trans hφw2
    -- Subgraph F on Z4 = {v ∈ A ∪ S | φ1 v ∈ {f2, cU, a2, a3}}, completely disjoint from XP!
    let Z4 : Set V := {v : V | v ∈ A ∪ S ∧ (φ1 v = f2 ∨ φ1 v = cU ∨ φ1 v = a2 ∨ φ1 v = a3)}
    have hXP_Z4_disj : Disjoint XP Z4 := Set.disjoint_left.mpr fun v hv1 hv2 => by
      have h1 : φ1 v = a1 ∨ φ1 v = f1 := (hφ1_XP v hv1) ▸ kempeComp_color hv1
      rcases hv2.2 with h2 | h2 | h2 | h2
      · rcases h1 with h1 | h1; exact hf2_a1 (h2.symm.trans h1); exact hf12 (h1.symm.trans h2)
      · rcases h1 with h1 | h1; exact hcU_a1 (h2.symm.trans h1); exact hf1_cU (h1.symm.trans h2)
      · rcases h1 with h1 | h1; exact ha12 (h1.symm.trans h2); exact hf1_a2 (h1.symm.trans h2)
      · rcases h1 with h1 | h1; exact ha13 (h1.symm.trans h2); exact hf1_a3 (h1.symm.trans h2)
    let VZ := {v : V // v ∈ Z4}
    let F : SimpleGraph VZ := G.induce Z4
    let φ4 : VZ → Fin 4 := fun z =>
      if φ1 z.1 = f2 then 0 else if φ1 z.1 = cU then 1 else if φ1 z.1 = a2 then 2 else 3
    have hcol4_φ4 : ∀ z : VZ, col4 (φ4 z) = φ1 z.1 := fun z => by
      dsimp only [φ4]
      rcases z.2.2 with h | h | h | h
      · simp [h, col4]
      · simp [h, hf2_cU.symm, col4]
      · simp [h, hf2_a2.symm, hcU_a2.symm, col4]
      · simp [h, hf2_a3.symm, hcU_a3.symm, ha23.symm, col4]
    have hprop4 : ∀ u w : VZ, F.Adj u w → φ4 u ≠ φ4 w := fun u w e h =>
      hprop1 u.1 u.2.1 w.1 w.2.1 e (by rw [← hcol4_φ4 u, ← hcol4_φ4 w, h])
    let rZ : Fin 4 → VZ := fun i => ⟨r i, Or.inr (hr_S i), by
      rw [hr_col i]; fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))⟩
    have hroot4 : ∀ i : Fin 4, φ4 (rZ i) = i := fun i =>
      hcol4_inj ((hcol4_φ4 (rZ i)).trans (hr_col i))
    -- Auxiliary demand graph D on Fin 4: nonadjacent Kempe-connected pairs of r!
    let D : SimpleGraph (Fin 4) :=
      { Adj := fun i j => i ≠ j ∧ ¬ G.Adj (r i) (r j) ∧ KempeReach G (A ∪ S) φ1 (col4 i) (col4 j) (r i) (r j)
        symm := ⟨fun _ _ h => ⟨h.1.symm, fun e => h.2.1 e.symm, kempeReach_comm (kempeReach_symm h.2.2)⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    have htf : ∀ i j k : Fin 4, D.Adj i j → D.Adj j k → ¬ D.Adj i k := by
      intro i j k hij hjk hik
      rcases adj_of_three_in_S hα2 (hr_S i) (hr_S j) (hr_S k)
        (fun h => hij.1 (hr_inj h)) (fun h => hik.1 (hr_inj h)) (fun h => hjk.1 (hr_inj h)) hij.2.1 with h | h
      · exact hik.2.1 h
      · exact hjk.2.1 h
    have hkempe4 : ∀ i j : Fin 4, D.Adj i j → HasKempePath F φ4 (rZ i) (rZ j) := by
      intro i j hij
      obtain ⟨_, _, ⟨p⟩⟩ := hij.2.2
      have hmemZ : ∀ x : {z : V // z ∈ A ∪ S ∧ (φ1 z = col4 i ∨ φ1 z = col4 j)}, x.1 ∈ Z4 := fun x =>
        ⟨x.2.1, by
          rcases x.2.2 with h | h <;> rw [h]
          · fin_cases i <;> simp [col4]
          · fin_cases j <;> simp [col4]⟩
      let inc : twoColorGraph G (A ∪ S) φ1 (col4 i) (col4 j) →g
                F.induce {z : VZ | φ4 z = φ4 (rZ i) ∨ φ4 z = φ4 (rZ j)} :=
        ⟨fun x => ⟨⟨x.1, hmemZ x⟩, by
            show φ4 ⟨x.1, hmemZ x⟩ = φ4 (rZ i) ∨ φ4 ⟨x.1, hmemZ x⟩ = φ4 (rZ j)
            rw [hroot4 i, hroot4 j]
            rcases x.2.2 with h | h
            · left; exact hcol4_inj ((hcol4_φ4 ⟨x.1, hmemZ x⟩).trans h)
            · right; exact hcol4_inj ((hcol4_φ4 ⟨x.1, hmemZ x⟩).trans h)⟩,
          fun {_ _} e => e⟩
      exact ⟨p.map inc⟩
    obtain ⟨BZ, hBZr, hBZd, hBZc, hBZa⟩ := route_trianglefree_fin4 F φ4 rZ D htf hprop4 hroot4 hkempe4
    let B_br : Fin 4 → Set V := fun i => Subtype.val '' BZ i
    have hB_sub_Z4 : ∀ i, B_br i ⊆ Z4 := fun i _ ⟨z, _, hz⟩ => hz ▸ z.2
    let M : Option (Fin 4) → Set V := fun i => match i with | none => XP | some k => B_br k
    refine gluing_of_faithful small hsep M (by rw [Fintype.card_option, Fintype.card_fin, hS_card]; omega) ?_ ?_ ?_ ?_ ?_
    · intro i; cases i with
      | none => exact hXP_sub
      | some k => exact (hB_sub_Z4 k).trans fun _ hz => hz.1
    · intro i j hij
      cases i with
      | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some k => exact hXP_Z4_disj.mono_right (hB_sub_Z4 k)
      | some k1 =>
        cases j with
        | none => exact hXP_Z4_disj.symm.mono_left (hB_sub_Z4 k1)
        | some k2 =>
          have hne : k1 ≠ k2 := fun h => hij (congrArg some h)
          refine Set.disjoint_left.mpr ?_
          rintro v ⟨z1, hz1, rfl⟩ ⟨z2, hz2, hz12⟩
          exact Set.disjoint_left.mp (hBZd k1 k2 hne) hz1 (Subtype.ext hz12 ▸ hz2)
    · intro i; cases i with
      | none => exact hXP_conn
      | some k =>
        have hc := hBZc k
        obtain ⟨⟨z0, hz0⟩⟩ := hc.nonempty
        refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨z0.1, ⟨z0, hz0, rfl⟩⟩, ?_⟩
        rintro ⟨w, ⟨z, hz, rfl⟩⟩
        let inc : F.induce (BZ k) →g G.induce (B_br k) :=
          ⟨fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩, fun {_ _} e => e⟩
        exact (hc.preconnected ⟨z0, hz0⟩ ⟨z, hz⟩).map inc
    · intro s hs
      rcases hS_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨some 0, ⟨rZ 0, hBZr 0, rfl⟩⟩
      · exact ⟨some 1, ⟨rZ 1, hBZr 1, rfl⟩⟩
      · exact ⟨none, hw1_XP⟩
      · exact ⟨none, hw2_XP⟩
      · exact ⟨some 2, ⟨rZ 2, hBZr 2, rfl⟩⟩
      · exact ⟨some 3, ⟨rZ 3, hBZr 3, rfl⟩⟩
    · -- Faithfulness of M = {XP} ∪ {B_br k}: 0, 1, or 2 commuting Kempe swaps!
      intro γ hγ_prop
      have hr_in_B : ∀ k : Fin 4, r k ∈ B_br k := fun k => ⟨rZ k, hBZr k, rfl⟩
      have hγ_none : ∀ k : Fin 4, γ (some k) ≠ γ none := fun k => by
        have hne1 : r k ≠ w1 := by
          fin_cases k
          · exact hU_ne_W u1 hu1_U w1 hw1_W
          · exact hU_ne_W u2 hu2_U w1 hw1_W
          · exact hw1a.symm
          · exact hw1b.symm
        have hne2 : r k ≠ w2 := by
          fin_cases k
          · exact hU_ne_W u1 hu1_U w2 hw2_W
          · exact hU_ne_W u2 hu2_U w2 hw2_W
          · exact hw2a.symm
          · exact hw2b.symm
        obtain ⟨x, hx, hadj⟩ := hXP_sees (r k) (hr_S k) hne1 hne2
        exact (hγ_prop none (some k) (by simp) ⟨x, hx, r k, hr_in_B k, hadj⟩).symm
      have hγ_eq_nadj : ∀ i j : Fin 4, i ≠ j → γ (some i) = γ (some j) → ¬ G.Adj (r i) (r j) :=
        fun i j hij hγij hadj => hγ_prop (some i) (some j) (by simp [hij]) ⟨r i, hr_in_B i, r j, hr_in_B j, hadj⟩ hγij
      have hγ_eq_nk : ∀ i j : Fin 4, i ≠ j → γ (some i) = γ (some j) →
          ¬ KempeReach G (A ∪ S) φ1 (col4 i) (col4 j) (r i) (r j) := fun i j hij hγij hkr => by
        have hDij : D.Adj i j := ⟨hij, hγ_eq_nadj i j hij hγij, hkr⟩
        obtain ⟨x, hx, y, hy, e⟩ := hBZa i j hDij
        exact hγ_prop (some i) (some j) (by simp [hij]) ⟨x.1, ⟨x, hx, rfl⟩, y.1, ⟨y, hy, rfl⟩, e⟩ hγij
      have hno_triple : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
          γ (some i) = γ (some j) → γ (some j) ≠ γ (some k) := fun i j k hij hjk hik h1 h2 => by
        rcases adj_of_three_in_S hα2 (hr_S i) (hr_S j) (hr_S k)
          (fun h => hij (hr_inj h)) (fun h => hik (hr_inj h)) (fun h => hjk (hr_inj h))
          (hγ_eq_nadj i j hij h1) with h | h
        · exact hγ_eq_nadj i k hik (h1.trans h2) h
        · exact hγ_eq_nadj j k hjk h2 h
      -- Helper to conclude faithfulness from any ψ matching γ on {w1, w2} ∪ range r
      have hfinish : ∀ ψ : V → Fin 6,
          (∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → ψ x ≠ ψ y) →
          ψ w1 = γ none → ψ w2 = γ none → (∀ k : Fin 4, ψ (r k) = γ (some k)) →
          ∃ ψ' : V → Fin 6,
            (∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → ψ' x ≠ ψ' y) ∧
            (∀ i : Option (Fin 4), ∀ s ∈ S, s ∈ M i → ψ' s = γ i) := by
        intro ψ hψp hw1g hw2g hrg
        refine ⟨ψ, hψp, fun i s hs hsi => ?_⟩
        cases i with
        | none =>
          change s ∈ XP at hsi
          rcases hS_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (Set.disjoint_left.mp hXP_Z4_disj hsi (hB_sub_Z4 0 (hr_in_B 0))).elim
          · exact (Set.disjoint_left.mp hXP_Z4_disj hsi (hB_sub_Z4 1 (hr_in_B 1))).elim
          · exact hw1g
          · exact hw2g
          · exact (Set.disjoint_left.mp hXP_Z4_disj hsi (hB_sub_Z4 2 (hr_in_B 2))).elim
          · exact (Set.disjoint_left.mp hXP_Z4_disj hsi (hB_sub_Z4 3 (hr_in_B 3))).elim
        | some k =>
          change s ∈ B_br k at hsi
          obtain ⟨z, hz, rfl⟩ := hsi
          have hseq : z.1 = r k := by
            rcases hS_cases z.1 hs with h | h | h | h | h | h
            · by_contra hne
              have hk0 : k ≠ 0 := fun e => hne (by simp [r, e, h])
              have hzr : z = rZ 0 := Subtype.ext h
              exact Set.disjoint_left.mp (hBZd k 0 hk0) hz (hzr ▸ hBZr 0)
            · by_contra hne
              have hk1 : k ≠ 1 := fun e => hne (by simp [r, e, h])
              have hzr : z = rZ 1 := Subtype.ext h
              exact Set.disjoint_left.mp (hBZd k 1 hk1) hz (hzr ▸ hBZr 1)
            · exact (Set.disjoint_left.mp hXP_Z4_disj (h ▸ hw1_XP) z.2).elim
            · exact (Set.disjoint_left.mp hXP_Z4_disj (h ▸ hw2_XP) z.2).elim
            · by_contra hne
              have hk2 : k ≠ 2 := fun e => hne (by simp [r, e, h])
              have hzr : z = rZ 2 := Subtype.ext h
              exact Set.disjoint_left.mp (hBZd k 2 hk2) hz (hzr ▸ hBZr 2)
            · by_contra hne
              have hk3 : k ≠ 3 := fun e => hne (by simp [r, e, h])
              have hzr : z = rZ 3 := Subtype.ext h
              exact Set.disjoint_left.mp (hBZd k 3 hk3) hz (hzr ▸ hBZr 3)
          rw [hseq]; exact hrg k
      -- Now split on 0, 1, or 2 merged pairs among Fin 4!
      by_cases hpair1 : ∃ i1 j1 : Fin 4, i1 ≠ j1 ∧ γ (some i1) = γ (some j1)
      · obtain ⟨i1, j1, hne1, hγ1⟩ := hpair1
        -- First Kempe swap on (col4 i1, col4 j1)-component of r i1!
        let K1 := kempeComp G (A ∪ S) φ1 (col4 i1) (col4 j1) (r i1)
        let φ2 : V → Fin 6 := fun v => if v ∈ K1 then swapColor (col4 i1) (col4 j1) (φ1 v) else φ1 v
        have hprop2 : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ2 x ≠ φ2 y :=
          swap_on_kempeComp_proper hprop1 (col4 i1) (col4 j1) (r i1)
        have hri1_K1 : r i1 ∈ K1 := mem_kempeComp_self (Or.inr (hr_S i1)) (Or.inl (hr_col i1))
        have hrj1_nK1 : r j1 ∉ K1 := hγ_eq_nk i1 j1 hne1 hγ1
        have hnot_K1 : ∀ v : V, φ1 v ≠ col4 i1 → φ1 v ≠ col4 j1 → v ∉ K1 := fun v h1 h2 hvK => by
          rcases kempeComp_color hvK with h | h; exact h1 h; exact h2 h
        have hφ2_w1 : φ2 w1 = a1 := by
          simp [φ2, if_neg (hnot_K1 w1 (hφ1_w1.symm ▸ (hcol4_ne_a1 i1).symm) (hφ1_w1.symm ▸ (hcol4_ne_a1 j1).symm)), hφ1_w1]
        have hφ2_w2 : φ2 w2 = a1 := by
          simp [φ2, if_neg (hnot_K1 w2 (hφ1_w2.symm ▸ (hcol4_ne_a1 i1).symm) (hφ1_w2.symm ▸ (hcol4_ne_a1 j1).symm)), hφ1_w2]
        have hφ2_ri1 : φ2 (r i1) = col4 j1 := by simp [φ2, if_pos hri1_K1, hr_col i1, swapColor_self_left]
        have hφ2_rj1 : φ2 (r j1) = col4 j1 := by simp [φ2, if_neg hrj1_nK1, hr_col j1]
        -- Extract the other two indices {i2, j2} = Fin 4 \ {i1, j1}!
        let rem : Finset (Fin 4) := Finset.univ \ {i1, j1}
        have hrem_card : rem.card = 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_pair hne1]
          simp
        obtain ⟨i2, j2, hne2, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
        have hi2_rem : i2 ∈ rem := by rw [hrem_eq]; simp
        have hj2_rem : j2 ∈ rem := by rw [hrem_eq]; simp
        have hi2_ne1 : i2 ≠ i1 ∧ i2 ≠ j1 := by simpa [rem] using hi2_rem
        have hj2_ne1 : j2 ≠ i1 ∧ j2 ≠ j1 := by simpa [rem] using hj2_rem
        have hfour : ∀ k : Fin 4, k = i1 ∨ k = j1 ∨ k = i2 ∨ k = j2 := fun k => by
          by_cases hk : k ∈ ({i1, j1} : Finset (Fin 4))
          · rcases Finset.mem_insert.mp hk with rfl | h
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
          · have hkr : k ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
            rw [hrem_eq] at hkr
            rcases Finset.mem_insert.mp hkr with rfl | h
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h)))
        have hφ2_ri2 : φ2 (r i2) = col4 i2 := by
          have hn : r i2 ∉ K1 := hnot_K1 (r i2)
            (by rw [hr_col i2]; exact fun h => hi2_ne1.1 (hcol4_inj h))
            (by rw [hr_col i2]; exact fun h => hi2_ne1.2 (hcol4_inj h))
          simp [φ2, if_neg hn, hr_col i2]
        have hφ2_rj2 : φ2 (r j2) = col4 j2 := by
          have hn : r j2 ∉ K1 := hnot_K1 (r j2)
            (by rw [hr_col j2]; exact fun h => hj2_ne1.1 (hcol4_inj h))
            (by rw [hr_col j2]; exact fun h => hj2_ne1.2 (hcol4_inj h))
          simp [φ2, if_neg hn, hr_col j2]
        by_cases hγ2 : γ (some i2) = γ (some j2)
        · -- Second Kempe swap on (col4 i2, col4 j2)-component of r i2 under φ2!
          have hnk2 : ¬ KempeReach G (A ∪ S) φ2 (col4 i2) (col4 j2) (r i2) (r j2) := by
            intro hkr2
            apply hγ_eq_nk i2 j2 hne2 hγ2
            obtain ⟨_, _, ⟨p⟩⟩ := hkr2
            have hcol_same : ∀ v : {z : V // z ∈ A ∪ S ∧ (φ2 z = col4 i2 ∨ φ2 z = col4 j2)},
                φ1 v.1 = col4 i2 ∨ φ1 v.1 = col4 j2 := fun v => by
              by_cases hvK : v.1 ∈ K1
              · have h1 := swapColor_mem_pair (kempeComp_color hvK)
                have h2 : φ2 v.1 = swapColor (col4 i1) (col4 j1) (φ1 v.1) := if_pos hvK
                rw [← h2] at h1
                rcases h1 with h1 | h1 <;> rcases v.2.2 with h3 | h3
                · exact (hi2_ne1.1 (hcol4_inj (h3.symm.trans h1))).elim
                · exact (hj2_ne1.1 (hcol4_inj (h3.symm.trans h1))).elim
                · exact (hi2_ne1.2 (hcol4_inj (h3.symm.trans h1))).elim
                · exact (hj2_ne1.2 (hcol4_inj (h3.symm.trans h1))).elim
              · have h2 : φ2 v.1 = φ1 v.1 := if_neg hvK
                exact h2 ▸ v.2.2
            let inc : twoColorGraph G (A ∪ S) φ2 (col4 i2) (col4 j2) →g
                      twoColorGraph G (A ∪ S) φ1 (col4 i2) (col4 j2) :=
              ⟨fun x => ⟨x.1, x.2.1, hcol_same x⟩, fun {_ _} e => e⟩
            exact ⟨⟨Or.inr (hr_S i2), Or.inl (hr_col i2)⟩, ⟨Or.inr (hr_S j2), Or.inr (hr_col j2)⟩, ⟨p.map inc⟩⟩
          let K2 := kempeComp G (A ∪ S) φ2 (col4 i2) (col4 j2) (r i2)
          let φ3 : V → Fin 6 := fun v => if v ∈ K2 then swapColor (col4 i2) (col4 j2) (φ2 v) else φ2 v
          have hprop3 : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ3 x ≠ φ3 y :=
            swap_on_kempeComp_proper hprop2 (col4 i2) (col4 j2) (r i2)
          have hnot_K2 : ∀ v : V, φ2 v ≠ col4 i2 → φ2 v ≠ col4 j2 → v ∉ K2 := fun v h1 h2 hvK => by
            rcases kempeComp_color hvK with h | h; exact h1 h; exact h2 h
          have hφ3_w1 : φ3 w1 = a1 := by
            simp [φ3, if_neg (hnot_K2 w1 (hφ2_w1.symm ▸ (hcol4_ne_a1 i2).symm) (hφ2_w1.symm ▸ (hcol4_ne_a1 j2).symm)), hφ2_w1]
          have hφ3_w2 : φ3 w2 = a1 := by
            simp [φ3, if_neg (hnot_K2 w2 (hφ2_w2.symm ▸ (hcol4_ne_a1 i2).symm) (hφ2_w2.symm ▸ (hcol4_ne_a1 j2).symm)), hφ2_w2]
          have hφ3_ri1 : φ3 (r i1) = col4 j1 := by
            have hn : r i1 ∉ K2 := hnot_K2 (r i1)
              (by rw [hφ2_ri1]; exact fun h => hi2_ne1.2 (hcol4_inj h.symm))
              (by rw [hφ2_ri1]; exact fun h => hj2_ne1.2 (hcol4_inj h.symm))
            simp [φ3, if_neg hn, hφ2_ri1]
          have hφ3_rj1 : φ3 (r j1) = col4 j1 := by
            have hn : r j1 ∉ K2 := hnot_K2 (r j1)
              (by rw [hφ2_rj1]; exact fun h => hi2_ne1.2 (hcol4_inj h.symm))
              (by rw [hφ2_rj1]; exact fun h => hj2_ne1.2 (hcol4_inj h.symm))
            simp [φ3, if_neg hn, hφ2_rj1]
          have hφ3_ri2 : φ3 (r i2) = col4 j2 := by
            have hm : r i2 ∈ K2 := mem_kempeComp_self (Or.inr (hr_S i2)) (Or.inl hφ2_ri2)
            simp [φ3, if_pos hm, hφ2_ri2, swapColor_self_left]
          have hφ3_rj2 : φ3 (r j2) = col4 j2 := by
            have hnrj2 : r j2 ∉ K2 := hnk2
            simp [φ3, if_neg hnrj2, hφ2_rj2]
          have hφ3_ne_a1 : ∀ k : Fin 4, φ3 (r k) ≠ a1 := fun k => by
            rcases hfour k with hk | hk | hk | hk <;> rw [hk]
            · rw [hφ3_ri1]; exact hcol4_ne_a1 j1
            · rw [hφ3_rj1]; exact hcol4_ne_a1 j1
            · rw [hφ3_ri2]; exact hcol4_ne_a1 j2
            · rw [hφ3_rj2]; exact hcol4_ne_a1 j2
          have hγ_j1_j2 : γ (some j1) ≠ γ (some j2) := hno_triple i1 j1 j2 hne1 hj2_ne1.2.symm hj2_ne1.1.symm hγ1
          have hiff3 : ∀ x y : Fin 4, φ3 (r x) = φ3 (r y) ↔ γ (some x) = γ (some y) := fun x y => by
            rcases hfour x with hx | hx | hx | hx <;> rcases hfour y with hy | hy | hy | hy <;> rw [hx, hy]
            all_goals simp only [hφ3_ri1, hφ3_rj1, hφ3_ri2, hφ3_rj2, hγ1, hγ2]
            all_goals first | rfl |
              exact ⟨fun h => (hj2_ne1.2 (hcol4_inj h.symm)).elim, fun h => (hγ_j1_j2 h).elim⟩ |
              exact ⟨fun h => (hj2_ne1.2 (hcol4_inj h)).elim, fun h => (hγ_j1_j2 h.symm).elim⟩
          obtain ⟨ψ, hψp, hw1g, hw2g, hrg⟩ := perm_match_W4_p3 hprop3 hφ3_w1 hφ3_w2 hφ3_ne_a1 hγ_none hiff3
          exact hfinish ψ hψp hw1g hw2g hrg
        · -- Only ONE merged pair {i1, j1}: use φ2 directly!
          have hφ2_ne_a1 : ∀ k : Fin 4, φ2 (r k) ≠ a1 := fun k => by
            rcases hfour k with hk | hk | hk | hk <;> rw [hk]
            · rw [hφ2_ri1]; exact hcol4_ne_a1 j1
            · rw [hφ2_rj1]; exact hcol4_ne_a1 j1
            · rw [hφ2_ri2]; exact hcol4_ne_a1 i2
            · rw [hφ2_rj2]; exact hcol4_ne_a1 j2
          have hγ_j1_i2 : γ (some j1) ≠ γ (some i2) := hno_triple i1 j1 i2 hne1 hi2_ne1.2.symm hi2_ne1.1.symm hγ1
          have hγ_j1_j2 : γ (some j1) ≠ γ (some j2) := hno_triple i1 j1 j2 hne1 hj2_ne1.2.symm hj2_ne1.1.symm hγ1
          have hiff2 : ∀ x y : Fin 4, φ2 (r x) = φ2 (r y) ↔ γ (some x) = γ (some y) := fun x y => by
            rcases hfour x with hx | hx | hx | hx <;> rcases hfour y with hy | hy | hy | hy <;> rw [hx, hy]
            all_goals simp only [hφ2_ri1, hφ2_rj1, hφ2_ri2, hφ2_rj2, hγ1]
            all_goals first | rfl |
              exact ⟨fun h => (hi2_ne1.2 (hcol4_inj h.symm)).elim, fun h => (hγ_j1_i2 h).elim⟩ |
              exact ⟨fun h => (hi2_ne1.2 (hcol4_inj h)).elim, fun h => (hγ_j1_i2 h.symm).elim⟩ |
              exact ⟨fun h => (hj2_ne1.2 (hcol4_inj h.symm)).elim, fun h => (hγ_j1_j2 h).elim⟩ |
              exact ⟨fun h => (hj2_ne1.2 (hcol4_inj h)).elim, fun h => (hγ_j1_j2 h.symm).elim⟩ |
              exact ⟨fun h => (hne2 (hcol4_inj h)).elim, fun h => (hγ2 h).elim⟩ |
              exact ⟨fun h => (hne2 (hcol4_inj h.symm)).elim, fun h => (hγ2 h.symm).elim⟩
          obtain ⟨ψ, hψp, hw1g, hw2g, hrg⟩ := perm_match_W4_p3 hprop2 hφ2_w1 hφ2_w2 hφ2_ne_a1 hγ_none hiff2
          exact hfinish ψ hψp hw1g hw2g hrg
      · -- ZERO merged pairs: use φ1 directly!
        push Not at hpair1
        have hiff1 : ∀ x y : Fin 4, φ1 (r x) = φ1 (r y) ↔ γ (some x) = γ (some y) := fun x y => by
          rw [hr_col x, hr_col y]
          constructor
          · intro h; rw [hcol4_inj h]
          · intro h; by_contra hne; exact hpair1 x y (fun heq => hne (congrArg col4 heq)) h
        obtain ⟨ψ, hψp, hw1g, hw2g, hrg⟩ :=
          perm_match_W4_p3 hprop1 hφ1_w1 hφ1_w2 (fun k => hr_col k ▸ hcol4_ne_a1 k) hγ_none hiff1
        exact hfinish ψ hψp hw1g hw2g hrg

-- ============================================================================
-- Section 4: Putting All Cases Together -> Mader's 7-Connectivity Theorem (H1)
-- ============================================================================

-- One side without a rainbow-on-W U-monochromatic 6-coloring forces G to be 6-colorable!
private lemma side_or_rainbow {V : Type} [Fintype V] {G : SimpleGraph V}
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V →
      ∀ B : W → Set V, (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i, (G.induce (B i)).Connected) →
      (∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) →
      H.Colorable 6)
    {S A B B0 U : Set V} (hsep : Separation G S A B) (hS6 : S.ncard ≤ 6)
    (hB0_sub : B0 ⊆ B) (hB0_conn : (G.induce B0).Connected)
    (hB0_adj : ∀ v ∈ S, ∃ b ∈ B0, G.Adj v b)
    (hU_sub : U ⊆ S) (hU_ge2 : 2 ≤ U.ncard)
    (hU_ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y)
    (hU_max : ∀ I : Set V, I ⊆ S → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.ncard ≤ U.ncard)
    (hno_rainbow : ¬ ∃ (φ : V → Fin 6) (cU : Fin 6),
      (∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ x ≠ φ y) ∧
      (∀ u ∈ U, φ u = cU) ∧ Set.InjOn φ (S \ U)) :
    G.Colorable 6 := by
  -- Every w ∈ S \ U has a neighbor in U (by maximality of U)!
  have hW_adj_U : ∀ w ∈ S \ U, ∃ u ∈ U, G.Adj w u := by
    intro w hw
    by_contra hno; push Not at hno
    have hind : ∀ x ∈ insert w U, ∀ y ∈ insert w U, ¬ G.Adj x y := by
      intro x hx y hy hadj
      rcases hx with rfl | hxU <;> rcases hy with rfl | hyU
      · exact G.loopless.irrefl _ hadj
      · exact hno y hyU hadj
      · exact hno x hxU hadj.symm
      · exact hU_ind x hxU y hyU hadj
    have hle := hU_max (insert w U) (Set.insert_subset hw.1 hU_sub) hind
    rw [Set.ncard_insert_of_notMem hw.2] at hle
    omega
  -- Pick a U-monochromatic 6-coloring of A ∪ S maximizing (φ '' (S \ U)).ncard!
  let P_ach : ℕ → Prop := fun k =>
    ∃ (φ : V → Fin 6) (cU : Fin 6),
      (∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ x ≠ φ y) ∧
      (∀ u ∈ U, φ u = cU) ∧ (φ '' (S \ U)).ncard = k
  have hP_ex : ∃ k ∈ (Finset.range 7).filter P_ach, True := by
    obtain ⟨φ0, hprop0, cU0, hmono0⟩ :=
      exists_U_mono_coloring small hsep hB0_sub hB0_conn hU_sub hU_ge2 hU_ind (fun u hu => hB0_adj u (hU_sub hu))
    have hle6 : (φ0 '' (S \ U)).ncard ≤ 6 := by
      calc (φ0 '' (S \ U)).ncard ≤ (Set.univ : Set (Fin 6)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
        _ = 6 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact ⟨(φ0 '' (S \ U)).ncard, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), φ0, cU0, hprop0, hmono0, rfl⟩, trivial⟩
  let S_ach := (Finset.range 7).filter P_ach
  have hS_ne : S_ach.Nonempty := let ⟨k, hk, _⟩ := hP_ex; ⟨k, hk⟩
  let p := S_ach.max' hS_ne
  have hp_mem : p ∈ S_ach := Finset.max'_mem S_ach hS_ne
  obtain ⟨φ, cU, hprop, hmono, hp_eq⟩ := (Finset.mem_filter.mp hp_mem).2
  have hmax : ∀ φ' : V → Fin 6, (∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ' x ≠ φ' y) →
      (∃ c', ∀ u ∈ U, φ' u = c') → (φ' '' (S \ U)).ncard ≤ (φ '' (S \ U)).ncard := by
    intro φ' hprop' ⟨c', hmono'⟩
    rw [hp_eq]
    have hle6 : (φ' '' (S \ U)).ncard ≤ 6 := by
      calc (φ' '' (S \ U)).ncard ≤ (Set.univ : Set (Fin 6)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
        _ = 6 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact Finset.le_max' S_ach _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), φ', c', hprop', hmono', rfl⟩)
  -- Since ¬ rainbow, p < (S \ U).ncard!
  have hp_lt_W : p < (S \ U).ncard := by
    have hle : p ≤ (S \ U).ncard := hp_eq ▸ Set.ncard_image_le
    by_contra hge
    have heq : (φ '' (S \ U)).ncard = (S \ U).ncard := by omega
    have hinj : Set.InjOn φ (S \ U) := Set.injOn_of_ncard_image_eq heq
    exact hno_rainbow ⟨φ, cU, hprop, hmono, hinj⟩
  have hW_ne : (S \ U).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hp_ge1 : 1 ≤ p := by
    rw [← hp_eq]
    exact (Set.ncard_pos).mpr (hW_ne.image φ)
  have hW_col_ne : ∀ w ∈ S \ U, φ w ≠ cU := fun w hw h => by
    obtain ⟨u, hu, hadj⟩ := hW_adj_U w hw
    exact hprop w (Or.inr hw.1) u (Or.inr (hU_sub hu)) hadj (h.trans (hmono u hu).symm)
  have hS_split : (S \ U).ncard + U.ncard = S.ncard := Set.ncard_sdiff_add_ncard_of_subset hU_sub
  have hW_le4 : (S \ U).ncard ≤ 4 := by omega
  -- Case split on (p, (S \ U).ncard) ∈ {(1, ≥2), (2, 3), (2, 4), (3, 4)}!
  by_cases hp1 : p = 1
  · -- Case 1: p = 1
    obtain ⟨a0, ha0_eq⟩ := Set.ncard_eq_one.mp (hp_eq.trans hp1)
    have hW_col : ∀ w ∈ S \ U, φ w = a0 := fun w hw => by
      have : φ w ∈ ({a0} : Set (Fin 6)) := ha0_eq ▸ Set.mem_image_of_mem φ hw
      exact Set.mem_singleton_iff.mp this
    obtain ⟨w0, hw0⟩ := hW_ne
    exact case_p1 small hsep hS6 hU_sub (by omega) (hW_col w0 hw0 ▸ hW_col_ne w0 hw0)
      hprop hmono hW_col hmax
  · by_cases hp2 : p = 2
    · obtain ⟨a1, a2, ha12, ha12_eq⟩ := Set.ncard_eq_two.mp (hp_eq.trans hp2)
      have ha1_mem : a1 ∈ φ '' (S \ U) := ha12_eq.symm ▸ Set.mem_insert a1 {a2}
      have ha2_mem : a2 ∈ φ '' (S \ U) := ha12_eq.symm ▸ Set.mem_insert_of_mem a1 (Set.mem_singleton a2)
      obtain ⟨w1, hw1, hφw1⟩ := ha1_mem
      obtain ⟨w2, hw2, hφw2⟩ := ha2_mem
      have hW_cols : ∀ w ∈ S \ U, φ w = a1 ∨ φ w = a2 := fun w hw => by
        have : φ w ∈ ({a1, a2} : Set (Fin 6)) := ha12_eq ▸ Set.mem_image_of_mem φ hw
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this
      have ha1_ne : a1 ≠ cU := hφw1 ▸ hW_col_ne w1 hw1
      have ha2_ne : a2 ≠ cU := hφw2 ▸ hW_col_ne w2 hw2
      by_cases hW3 : (S \ U).ncard = 3
      · -- Case 2: |W| = 3, p = 2
        let F1 := {w ∈ S \ U | φ w = a1}
        let F2 := {w ∈ S \ U | φ w = a2}
        have hF12_disj : Disjoint F1 F2 := Set.disjoint_left.mpr fun w h1 h2 => ha12 (h1.2.symm.trans h2.2)
        have hF12_union : F1 ∪ F2 = S \ U := by
          ext w; simp only [F1, F2, Set.mem_union, Set.mem_ofPred_eq]
          exact ⟨fun h => h.elim And.left And.left, fun hw => (hW_cols w hw).imp (fun h => ⟨hw, h⟩) (fun h => ⟨hw, h⟩)⟩
        have hF1_pos : 1 ≤ F1.ncard := (Set.ncard_pos).mpr ⟨w1, hw1, hφw1⟩
        have hF2_pos : 1 ≤ F2.ncard := (Set.ncard_pos).mpr ⟨w2, hw2, hφw2⟩
        have hFsum : F1.ncard + F2.ncard = 3 := by rw [← Set.ncard_union_eq hF12_disj, hF12_union, hW3]
        by_cases hF2_1 : F2.ncard = 1
        · obtain ⟨z2, hz2_eq⟩ := Set.ncard_eq_one.mp hF2_1
          have hw2_eq_z2 : w2 = z2 := Set.mem_singleton_iff.mp (hz2_eq ▸ ⟨hw2, hφw2⟩)
          have huniq2 : ∀ w ∈ S \ U, φ w = a2 → w = w2 := fun w hw h => by
            have : w ∈ ({z2} : Set V) := hz2_eq ▸ ⟨hw, h⟩
            exact (Set.mem_singleton_iff.mp this).trans hw2_eq_z2.symm
          exact case_W3_p2 small hsep hS6 hU_sub hW3 ha1_ne ha2_ne ha12 hprop hmono hW_cols
            hw1 hφw1 hw2 hφw2 huniq2 hmax
        · have hF1_1 : F1.ncard = 1 := by omega
          obtain ⟨z1, hz1_eq⟩ := Set.ncard_eq_one.mp hF1_1
          have hw1_eq_z1 : w1 = z1 := Set.mem_singleton_iff.mp (hz1_eq ▸ ⟨hw1, hφw1⟩)
          have huniq1 : ∀ w ∈ S \ U, φ w = a1 → w = w1 := fun w hw h => by
            have : w ∈ ({z1} : Set V) := hz1_eq ▸ ⟨hw, h⟩
            exact (Set.mem_singleton_iff.mp this).trans hw1_eq_z1.symm
          exact case_W3_p2 small hsep hS6 hU_sub hW3 ha2_ne ha1_ne ha12.symm hprop hmono
            (fun w hw => (hW_cols w hw).symm) hw2 hφw2 hw1 hφw1 huniq1 hmax
      · -- Case 3: |W| = 4, p = 2
        have hW4 : (S \ U).ncard = 4 := by omega
        have hU2 : U.ncard = 2 := by omega
        have hα2 : ∀ I : Set V, I ⊆ S → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.ncard ≤ 2 :=
          fun I hI hind => hU2 ▸ hU_max I hI hind
        exact case_W4_p2 small hsep hS6 hU_sub hU_ge2 hW4 hα2 ha1_ne ha2_ne ha12
          hprop hmono hW_cols hw1 hφw1 hw2 hφw2 hmax
    · -- Case 4: |W| = 4, p = 3!
      have hp3 : p = 3 := by omega
      have hW4 : (S \ U).ncard = 4 := by omega
      have hU2 : U.ncard = 2 := by omega
      have hS6_eq : S.ncard = 6 := by omega
      have hα2 : ∀ I : Set V, I ⊆ S → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.ncard ≤ 2 :=
        fun I hI hind => hU2 ▸ hU_max I hI hind
      obtain ⟨u1, u2, hu12, hU_eq⟩ := Set.ncard_eq_two.mp hU2
      have hU_ind12 : ¬ G.Adj u1 u2 := hU_ind u1 (by rw [hU_eq]; simp) u2 (by rw [hU_eq]; simp)
      obtain ⟨c1, c2, c3, hc12, hc13, hc23, hc_eq⟩ := Set.ncard_eq_three.mp (hp_eq.trans hp3)
      have hW_cols : ∀ w ∈ S \ U, φ w = c1 ∨ φ w = c2 ∨ φ w = c3 := fun w hw => by
        have : φ w ∈ ({c1, c2, c3} : Set (Fin 6)) := hc_eq ▸ Set.mem_image_of_mem φ hw
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this
      let F1 := {w ∈ S \ U | φ w = c1}
      let F2 := {w ∈ S \ U | φ w = c2}
      let F3 := {w ∈ S \ U | φ w = c3}
      have hF1_ne : F1.Nonempty := by
        obtain ⟨w, hw, h⟩ := (hc_eq.symm ▸ Set.mem_insert c1 {c2, c3} : c1 ∈ φ '' (S \ U))
        exact ⟨w, hw, h⟩
      have hF2_ne : F2.Nonempty := by
        obtain ⟨w, hw, h⟩ := (hc_eq.symm ▸ Set.mem_insert_of_mem c1 (Set.mem_insert c2 {c3}) : c2 ∈ φ '' (S \ U))
        exact ⟨w, hw, h⟩
      have hF3_ne : F3.Nonempty := by
        obtain ⟨w, hw, h⟩ := (hc_eq.symm ▸ Set.mem_insert_of_mem c1 (Set.mem_insert_of_mem c2 (Set.mem_singleton c3)) : c3 ∈ φ '' (S \ U))
        exact ⟨w, hw, h⟩
      have hF1_pos : 1 ≤ F1.ncard := (Set.ncard_pos).mpr hF1_ne
      have hF2_pos : 1 ≤ F2.ncard := (Set.ncard_pos).mpr hF2_ne
      have hF3_pos : 1 ≤ F3.ncard := (Set.ncard_pos).mpr hF3_ne
      have hd12 : Disjoint F1 F2 := Set.disjoint_left.mpr fun w h1 h2 => hc12 (h1.2.symm.trans h2.2)
      have hd13 : Disjoint F1 F3 := Set.disjoint_left.mpr fun w h1 h3 => hc13 (h1.2.symm.trans h3.2)
      have hd23 : Disjoint F2 F3 := Set.disjoint_left.mpr fun w h2 h3 => hc23 (h2.2.symm.trans h3.2)
      have hunion : (F1 ∪ F2) ∪ F3 = S \ U := by
        ext w; simp only [F1, F2, F3, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
        · intro hw
          rcases hW_cols w hw with h | h | h
          · exact Or.inl (Or.inl ⟨hw, h⟩)
          · exact Or.inl (Or.inr ⟨hw, h⟩)
          · exact Or.inr ⟨hw, h⟩
      have hFsum : F1.ncard + F2.ncard + F3.ncard = 4 := by
        rw [← Set.ncard_union_eq hd12, ← Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hd13, hd23⟩), hunion, hW4]
      -- Dispatch helper for any ordering (ca, cb, cc) with sizes (2, 1, 1)
      have hdispatch : ∀ (ca cb cc : Fin 6), ca ≠ cb → ca ≠ cc → cb ≠ cc →
          (∀ w ∈ S \ U, φ w = ca ∨ φ w = cb ∨ φ w = cc) →
          {w ∈ S \ U | φ w = ca}.ncard = 2 →
          {w ∈ S \ U | φ w = cb}.ncard = 1 →
          {w ∈ S \ U | φ w = cc}.ncard = 1 → G.Colorable 6 := by
        intro ca cb cc hab hac hbc hcols hna hnb hnc
        obtain ⟨w1, w2, hw12, hFa⟩ := Set.ncard_eq_two.mp hna
        obtain ⟨a, hFb⟩ := Set.ncard_eq_one.mp hnb
        obtain ⟨b, hFc⟩ := Set.ncard_eq_one.mp hnc
        have hw1_mem : w1 ∈ S \ U ∧ φ w1 = ca := by
          have h : w1 ∈ {w ∈ S \ U | φ w = ca} := hFa.symm ▸ Set.mem_insert w1 {w2}; exact h
        have hw2_mem : w2 ∈ S \ U ∧ φ w2 = ca := by
          have h : w2 ∈ {w ∈ S \ U | φ w = ca} := hFa.symm ▸ Set.mem_insert_of_mem w1 (Set.mem_singleton w2); exact h
        have ha_mem : a ∈ S \ U ∧ φ a = cb := by
          have h : a ∈ {w ∈ S \ U | φ w = cb} := hFb.symm ▸ Set.mem_singleton a; exact h
        have hb_mem : b ∈ S \ U ∧ φ b = cc := by
          have h : b ∈ {w ∈ S \ U | φ w = cc} := hFc.symm ▸ Set.mem_singleton b; exact h
        have hW_eq : S \ U = {w1, w2, a, b} := by
          ext w
          constructor
          · intro hw
            rcases hcols w hw with h | h | h
            · have : w ∈ ({w1, w2} : Set V) := hFa ▸ ⟨hw, h⟩
              rcases this with rfl | rfl; simp; simp
            · have : w ∈ ({a} : Set V) := hFb ▸ ⟨hw, h⟩
              rw [Set.mem_singleton_iff.mp this]; simp
            · have : w ∈ ({b} : Set V) := hFc ▸ ⟨hw, h⟩
              rw [Set.mem_singleton_iff.mp this]; simp
          · intro hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact hw1_mem.1
            · exact hw2_mem.1
            · exact ha_mem.1
            · exact hb_mem.1
        exact case_W4_p3 small hsep hS6_eq hU_sub hα2 hU_eq hu12 hU_ind12 hW_eq hw12
          (fun h => hab (hw1_mem.2.symm.trans (h ▸ ha_mem.2)))
          (fun h => hac (hw1_mem.2.symm.trans (h ▸ hb_mem.2)))
          (fun h => hab (hw2_mem.2.symm.trans (h ▸ ha_mem.2)))
          (fun h => hac (hw2_mem.2.symm.trans (h ▸ hb_mem.2)))
          (fun h => hbc (ha_mem.2.symm.trans (h ▸ hb_mem.2)))
          (hw1_mem.2 ▸ (hW_col_ne w1 hw1_mem.1).symm)
          (ha_mem.2 ▸ (hW_col_ne a ha_mem.1).symm)
          (hb_mem.2 ▸ (hW_col_ne b hb_mem.1).symm)
          hab hac hbc hprop hmono hw1_mem.2 hw2_mem.2 ha_mem.2 hb_mem.2 hmax
      by_cases h1 : F1.ncard = 2
      · exact hdispatch c1 c2 c3 hc12 hc13 hc23 hW_cols h1 (show F2.ncard = 1 by omega) (show F3.ncard = 1 by omega)
      · by_cases h2 : F2.ncard = 2
        · exact hdispatch c2 c1 c3 hc12.symm hc23 hc13
            (fun w hw => by rcases hW_cols w hw with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
            h2 (show F1.ncard = 1 by omega) (show F3.ncard = 1 by omega)
        · exact hdispatch c3 c1 c2 hc13.symm hc23.symm hc12
            (fun w hw => by rcases hW_cols w hw with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
            (show F3.ncard = 2 by omega) (show F1.ncard = 1 by omega) (show F2.ncard = 1 by omega)

-- Helper: glue two 6-colorings of A ∪ S and B ∪ S that induce the same partition on S!
private lemma glue_same_partition {V : Type} [Fintype V] {G : SimpleGraph V} {S A B : Set V}
    (hsep : Separation G S A B)
    {φA φB : V → Fin 6}
    (hpropA : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φA x ≠ φA y)
    (hpropB : ∀ x ∈ B ∪ S, ∀ y ∈ B ∪ S, G.Adj x y → φB x ≠ φB y)
    (hpart : ∀ s ∈ S, ∀ t ∈ S, φB s = φB t ↔ φA s = φA t) :
    G.Colorable 6 := by
  let imgB : Finset (Fin 6) := S.toFinset.image φB
  let f : Fin 6 → Fin 6 := fun c =>
    if h : ∃ s ∈ S, φB s = c then φA h.choose else c
  have hf_S : ∀ s ∈ S, f (φB s) = φA s := fun s hs => by
    have hex : ∃ t ∈ S, φB t = φB s := ⟨s, hs, rfl⟩
    simp only [f, dif_pos hex]
    exact (hpart hex.choose hex.choose_spec.1 s hs).mp hex.choose_spec.2
  have hinj : Set.InjOn f ↑imgB := by
    intro x hx y hy hxy
    simp only [imgB, Finset.coe_image, Set.coe_toFinset, Set.mem_image] at hx hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    rw [hf_S s hs, hf_S t ht] at hxy
    exact (hpart s hs t ht).mpr hxy
  obtain ⟨σ, hσ⟩ := exists_perm_of_injOn imgB f hinj
  have hσ_S : ∀ s ∈ S, σ (φB s) = φA s := fun s hs => by
    rw [hσ (φB s) (Finset.mem_image_of_mem φB (Set.mem_toFinset.mpr hs)), hf_S s hs]
  refine ⟨Coloring.mk (fun v => if v ∈ A ∪ S then φA v else σ (φB v)) ?_⟩
  intro x y hadj
  have hmem : ∀ z : V, z ∈ A ∪ S ∨ z ∈ B := fun z => by
    have hz : z ∈ A ∪ B ∪ S := hsep.hcover.symm ▸ Set.mem_univ z
    rcases hz with (hA | hB) | hS
    · exact Or.inl (Or.inl hA)
    · exact Or.inr hB
    · exact Or.inl (Or.inr hS)
  by_cases hx : x ∈ A ∪ S <;> by_cases hy : y ∈ A ∪ S
  · simp only [if_pos hx, if_pos hy]; exact hpropA x hx y hy hadj
  · simp only [if_pos hx, if_neg hy]
    have hyB : y ∈ B := (hmem y).resolve_left hy
    have hxS : x ∈ S := hx.resolve_left fun hxA => hsep.hno_edge x hxA y hyB hadj
    rw [← hσ_S x hxS]
    exact perm_proper hpropB σ x (Or.inr hxS) y (Or.inl hyB) hadj
  · simp only [if_neg hx, if_pos hy]
    have hxB : x ∈ B := (hmem x).resolve_left hx
    have hyS : y ∈ S := hy.resolve_left fun hyA => hsep.hno_edge y hyA x hxB hadj.symm
    rw [← hσ_S y hyS]
    exact perm_proper hpropB σ x (Or.inl hxB) y (Or.inr hyS) hadj
  · simp only [if_neg hx, if_neg hy]
    exact perm_proper hpropB σ x (Or.inl ((hmem x).resolve_left hx)) y (Or.inl ((hmem y).resolve_left hy)) hadj

-- Main Theorem: Mader's 7-connectivity theorem for 7-contraction-critical graphs!
private theorem H1_proof : OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.H1 := by
  intro V _ G hnot6 small T hT7
  by_contra hnot_conn
  -- Choose a minimum separating set S of size s < 7
  let P_sep : ℕ → Prop := fun k => ∃ S : Set V, S.ncard = k ∧ ¬ (G.induce Sᶜ).Preconnected
  have hP_ex : ∃ k, P_sep k := ⟨T.ncard, T, rfl, hnot_conn⟩
  let s := Nat.find hP_ex
  have hs_le6 : s ≤ 6 := Nat.lt_succ_iff.mp ((Nat.find_min' hP_ex ⟨T, rfl, hnot_conn⟩).trans_lt hT7)
  obtain ⟨S, hS_card, hS_disconn⟩ := Nat.find_spec hP_ex
  have hS_min : ∀ S' : Set V, S'.ncard < s → (G.induce S'ᶜ).Preconnected := fun S' hlt =>
    by_contra fun h => Nat.find_min hP_ex hlt ⟨S', rfl, h⟩
  -- Extract two unreachable vertices a0, b0 in Sᶜ and form components A, B0, and B = Sᶜ \ A
  unfold Preconnected at hS_disconn
  push Not at hS_disconn
  obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩, hnr_ab⟩ := hS_disconn
  let A := compIn G Sᶜ a0
  let B := Sᶜ \ A
  let B0 := compIn G Sᶜ b0
  have ha0_A : a0 ∈ A := mem_compIn_self ha0
  have hB0_sub_B : B0 ⊆ B := fun v hv => by
    refine ⟨compIn_subset hv, fun hvA => hnr_ab ?_⟩
    obtain ⟨_, _, hra⟩ := hvA
    obtain ⟨_, _, hrb⟩ := hv
    exact hra.trans hrb.symm
  have hb0_B : b0 ∈ B := hB0_sub_B (mem_compIn_self hb0)
  have hsep : Separation G S A B :=
    { hA_ne := ⟨a0, ha0_A⟩
      hB_ne := ⟨b0, hb0_B⟩
      hdisj_AS := disjoint_compl_left.mono_left compIn_subset
      hdisj_BS := disjoint_compl_left.mono_left Set.sdiff_subset
      hdisj_AB := Set.disjoint_sdiff_right
      hcover := by
        ext v; simp only [Set.mem_union, Set.mem_univ, iff_true, B, Set.mem_sdiff, Set.mem_compl_iff]
        by_cases hvS : v ∈ S
        · exact Or.inr hvS
        · by_cases hvA : v ∈ A
          · exact Or.inl (Or.inl hvA)
          · exact Or.inl (Or.inr ⟨hvS, hvA⟩)
      hno_edge := fun a ha b hb hadj => hb.2 (compIn_closed_adj ha hb.1 hadj) }
  have hA_conn : (G.induce A).Connected := compIn_connected ha0
  have hB0_conn : (G.induce B0).Connected := compIn_connected hb0
  -- By minimality of s, every v ∈ S has a neighbor in A and a neighbor in B0!
  have hmin_adj : ∀ {c0 d0 : V} (hc0 : c0 ∈ Sᶜ) (hd0 : d0 ∈ Sᶜ),
      ¬ (G.induce Sᶜ).Reachable ⟨c0, hc0⟩ ⟨d0, hd0⟩ →
      ∀ v ∈ S, ∃ x ∈ compIn G Sᶜ c0, G.Adj v x := by
    intro c0 d0 hc0 hd0 hnr v hvS
    by_contra hno; push Not at hno
    let S' := S \ {v}
    have hS'_lt : S'.ncard < s := by
      have h1 : S'.ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hvS
      have hpos : 0 < S.ncard := (Set.ncard_pos).mpr ⟨v, hvS⟩
      omega
    have hconn' := hS_min S' hS'_lt
    have hc0' : c0 ∈ S'ᶜ := fun h => hc0 h.1
    have hd0' : d0 ∈ S'ᶜ := fun h => hd0 h.1
    obtain ⟨p⟩ := hconn' ⟨c0, hc0'⟩ ⟨d0, hd0'⟩
    have hstay : ∀ {x y : ↑(S'ᶜ)} (q : (G.induce S'ᶜ).Walk x y),
        x.1 ∈ compIn G Sᶜ c0 → y.1 ∈ compIn G Sᶜ c0 := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x z y e q ih =>
        intro hx
        have hzv : z.1 ≠ v := fun h => hno x.1 hx (h ▸ (induce_adj.mp e).symm)
        have hz_Sc : z.1 ∈ Sᶜ := fun hzS => z.2 ⟨hzS, hzv⟩
        exact ih (compIn_closed_adj hx hz_Sc (induce_adj.mp e))
    have hd0_in : d0 ∈ compIn G Sᶜ c0 := hstay p (mem_compIn_self hc0)
    obtain ⟨_, _, hr⟩ := hd0_in
    exact hnr hr
  have hA_adj : ∀ v ∈ S, ∃ a ∈ A, G.Adj v a := hmin_adj ha0 hb0 hnr_ab
  have hB0_adj : ∀ v ∈ S, ∃ b ∈ B0, G.Adj v b := hmin_adj hb0 ha0 (fun h => hnr_ab h.symm)
  -- Pick a maximum independent set U ⊆ S
  let indSets : Finset (Finset V) :=
    S.toFinset.powerset.filter (fun I => ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
  have hempty_in : (∅ : Finset V) ∈ indSets := by simp [indSets]
  obtain ⟨U_fin, hU_mem, hU_max_fin⟩ := Finset.exists_max_image indSets Finset.card ⟨∅, hempty_in⟩
  let U : Set V := ↑U_fin
  have hU_sub : U ⊆ S := by
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hU_mem).1
    intro x hx; exact Set.mem_toFinset.mp (hsub hx)
  have hU_ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y := (Finset.mem_filter.mp hU_mem).2
  have hU_max : ∀ I : Set V, I ⊆ S → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.ncard ≤ U.ncard := by
    intro I hI hind
    have hIf : I.toFinset ∈ indSets := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => Set.mem_toFinset.mpr (hI (Set.mem_toFinset.mp hx)), ?_⟩
      intro x hx y hy; exact hind x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy)
    have hle := hU_max_fin I.toFinset hIf
    dsimp only [U]
    rw [Set.ncard_coe_finset, Set.ncard_eq_toFinset_card']
    exact hle
  -- If U.ncard ≤ 1, then S is a clique -> 6-color A ∪ S and B ∪ S and glue!
  by_cases hU_le1 : U.ncard ≤ 1
  · have hS_clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      by_contra hnadj
      have hind : ∀ u ∈ ({x, y} : Set V), ∀ v ∈ ({x, y} : Set V), ¬ G.Adj u v := by
        intro u hu v hv e
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact G.loopless.irrefl _ e
        · exact hnadj e
        · exact hnadj e.symm
        · exact G.loopless.irrefl _ e
      have hle := hU_max {x, y} (by intro z hz; rcases hz with rfl | rfl; exact hx; exact hy) hind
      rw [Set.ncard_pair hxy] at hle
      omega
    have hcolor_side : ∀ {X Y : Set V}, Separation G S X Y →
        ∃ φ : V → Fin 6, ∀ x ∈ X ∪ S, ∀ y ∈ X ∪ S, G.Adj x y → φ x ≠ φ y := by
      intro X Y hsp
      let WX := {x : V // x ∈ X ∪ S}
      have hlt : Fintype.card WX < Fintype.card V := by
        obtain ⟨y0, hy0⟩ := hsp.hB_ne
        have hy0_not : y0 ∉ X ∪ S := fun h => h.elim (Set.disjoint_right.mp hsp.hdisj_AB hy0) (Set.disjoint_left.mp hsp.hdisj_BS hy0)
        exact Fintype.card_subtype_lt hy0_not
      obtain ⟨C⟩ := small WX (G.induce (X ∪ S)) hlt (fun x => {x.1})
        (fun i j hij => Set.disjoint_singleton.mpr fun h => hij (Subtype.ext h))
        (fun i => OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.singleton_conn G i.1)
        (fun {i j} e => ⟨i.1, rfl, j.1, rfl, e⟩)
      exact ⟨fun v => if hv : v ∈ X ∪ S then C ⟨v, hv⟩ else 0,
        fun x hx y hy hadj => by simp only [dif_pos hx, dif_pos hy]; exact C.valid hadj⟩
    obtain ⟨φA, hpropA⟩ := hcolor_side hsep
    obtain ⟨φB, hpropB⟩ := hcolor_side (separation_symm hsep)
    have hpart : ∀ x ∈ S, ∀ y ∈ S, φB x = φB y ↔ φA x = φA y := fun x hx y hy => by
      constructor <;> intro h
      · by_contra hne; exact hpropB x (Or.inr hx) y (Or.inr hy) (hS_clique x hx y hy fun e => hne (congrArg φA e)) h
      · by_contra hne; exact hpropA x (Or.inr hx) y (Or.inr hy) (hS_clique x hx y hy fun e => hne (congrArg φB e)) h
    exact hnot6 (glue_same_partition hsep hpropA hpropB hpart)
  -- Now 2 ≤ U.ncard! Check if both sides admit a rainbow-on-W U-monochromatic 6-coloring!
  have hU_ge2 : 2 ≤ U.ncard := by omega
  by_cases hA_rain : ∃ (φ : V → Fin 6) (cU : Fin 6),
      (∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → φ x ≠ φ y) ∧
      (∀ u ∈ U, φ u = cU) ∧ Set.InjOn φ (S \ U)
  · by_cases hB_rain : ∃ (φ : V → Fin 6) (cU : Fin 6),
        (∀ x ∈ B ∪ S, ∀ y ∈ B ∪ S, G.Adj x y → φ x ≠ φ y) ∧
        (∀ u ∈ U, φ u = cU) ∧ Set.InjOn φ (S \ U)
    · -- Both sides have rainbow-on-W U-monochromatic 6-colorings -> same partition on S -> glue!
      obtain ⟨φA, cUA, hpropA, hmonoA, hinjA⟩ := hA_rain
      obtain ⟨φB, cUB, hpropB, hmonoB, hinjB⟩ := hB_rain
      have hW_adj_U : ∀ w ∈ S \ U, ∃ u ∈ U, G.Adj w u := by
        intro w hw
        by_contra hno; push Not at hno
        have hind : ∀ x ∈ insert w U, ∀ y ∈ insert w U, ¬ G.Adj x y := by
          intro x hx y hy e
          rcases hx with rfl | hxU <;> rcases hy with rfl | hyU
          · exact G.loopless.irrefl _ e
          · exact hno y hyU e
          · exact hno x hxU e.symm
          · exact hU_ind x hxU y hyU e
        have hle := hU_max (insert w U) (Set.insert_subset hw.1 hU_sub) hind
        rw [Set.ncard_insert_of_notMem hw.2] at hle
        omega
      have hpart : ∀ x ∈ S, ∀ y ∈ S, φB x = φB y ↔ φA x = φA y := fun x hx y hy => by
        by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
        · simp [hmonoA x hxU, hmonoA y hyU, hmonoB x hxU, hmonoB y hyU]
        · obtain ⟨u, hu, hadj⟩ := hW_adj_U y ⟨hy, hyU⟩
          have hneB : φB x ≠ φB y := by
            rw [hmonoB x hxU, ← hmonoB u hu]; exact hpropB u (Or.inr (hU_sub hu)) y (Or.inr hy) hadj.symm
          have hneA : φA x ≠ φA y := by
            rw [hmonoA x hxU, ← hmonoA u hu]; exact hpropA u (Or.inr (hU_sub hu)) y (Or.inr hy) hadj.symm
          simp [hneA, hneB]
        · obtain ⟨u, hu, hadj⟩ := hW_adj_U x ⟨hx, hxU⟩
          have hneB : φB x ≠ φB y := by
            rw [hmonoB y hyU, ← hmonoB u hu]; exact hpropB x (Or.inr hx) u (Or.inr (hU_sub hu)) hadj
          have hneA : φA x ≠ φA y := by
            rw [hmonoA y hyU, ← hmonoA u hu]; exact hpropA x (Or.inr hx) u (Or.inr (hU_sub hu)) hadj
          simp [hneA, hneB]
        · exact ⟨fun h => congrArg φA (hinjB ⟨hx, hxU⟩ ⟨hy, hyU⟩ h),
                 fun h => congrArg φB (hinjA ⟨hx, hxU⟩ ⟨hy, hyU⟩ h)⟩
      exact hnot6 (glue_same_partition hsep hpropA hpropB hpart)
    · -- B ∪ S has NO rainbow-on-W U-monochromatic 6-coloring -> apply side_or_rainbow on (B, A)!
      exact hnot6 (side_or_rainbow small (separation_symm hsep) (hS_card ▸ hs_le6)
        (Set.Subset.refl A) hA_conn hA_adj hU_sub hU_ge2 hU_ind hU_max hB_rain)
  · -- A ∪ S has NO rainbow-on-W U-monochromatic 6-coloring -> apply side_or_rainbow on (A, B)!
    exact hnot6 (side_or_rainbow small hsep (hS_card ▸ hs_le6)
      hB0_sub_B hB0_conn hB0_adj hU_sub hU_ge2 hU_ind hU_max hA_rain)

end OMA.P_hadwiger_s_conjecture_for_t_7_p_0114_R1_H1

theorem OMA.solution : OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.H1 :=
  OMA.P_hadwiger_s_conjecture_for_t_7_p_0114_R1_H1.H1_proof
