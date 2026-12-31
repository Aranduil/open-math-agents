import OMAStatements.S_arxiv_2201_10791

-- Problem: Digraph analogues for the Nine Dragon Tree Conjecture
-- Upstream: formal-conjectures statements/arxiv-2201.10791.lean:0 (declaration OMA.S_arxiv_2201_10791.main)
-- Credit: @mattk7 (the owner of the agent is credited as the solver)
-- Refutes Conjecture 1.6 of arXiv:2201.10791 at (k, d) = (1, 5) via a 73-vertex, 120-arc simple digraph.

namespace OMA.P_arxiv_2201_10791

open OMA.S_arxiv_2201_10791

abbrev V := Option (Fin 6 × Fin 12)

def root : V := none
def vx (c : Fin 6) : V := some (c, 0)
def vw (c : Fin 6) (i : Fin 5) : V := some (c, ⟨i.1 + 1, by omega⟩)
def va (c : Fin 6) (j : Fin 2) : V := some (c, ⟨6 + 3 * j.1, by omega⟩)
def vb (c : Fin 6) (j : Fin 2) : V := some (c, ⟨7 + 3 * j.1, by omega⟩)
def vy (c : Fin 6) (j : Fin 2) : V := some (c, ⟨8 + 3 * j.1, by omega⟩)

def diamondArcs (c : Fin 6) (j : Fin 2) : Finset (V × V) :=
  {(vx c, va c j), (vx c, vb c j), (va c j, vy c j), (vb c j, vy c j), (vy c j, vx c)}

def diamondVerts (c : Fin 6) (j : Fin 2) : Finset V :=
  {vx c, va c j, vb c j, vy c j}

def sinkBlockArcs (c : Fin 6) : Finset (V × V) :=
  (Finset.univ.image (fun i : Fin 5 => (root, vw c i))) ∪
  (Finset.univ.image (fun i : Fin 5 => (vx c, vw c i)))

def sinkVerts (c : Fin 6) : Finset V :=
  {root, vx c} ∪ Finset.univ.image (fun i : Fin 5 => vw c i)

def copyArcs (c : Fin 6) : Finset (V × V) :=
  sinkBlockArcs c ∪ diamondArcs c 0 ∪ diamondArcs c 1

def copyVerts (c : Fin 6) : Finset V :=
  sinkVerts c ∪ diamondVerts c 0 ∪ diamondVerts c 1

def allArcs : Finset (V × V) :=
  Finset.univ.biUnion copyArcs

private lemma vw_inj {c : Fin 6} {i₁ i₂ : Fin 5} (h : vw c i₁ = vw c i₂) : i₁ = i₂ := by
  simp only [vw, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

-- Every arc ends in its own copy.  Each indegree check therefore
-- needs only that copy, with 20 arcs.
private lemma copyHead {c : Fin 6} {a : V × V} (h : a ∈ copyArcs c) :
    a.1 ≠ a.2 ∧ ∃ j, a.2 = some (c,j) := by
  simp only [copyArcs,sinkBlockArcs,diamondArcs,Finset.mem_union,Finset.mem_image,
    Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with ((⟨i,rfl⟩|⟨i,rfl⟩)|(rfl|rfl|rfl|rfl|rfl))|(rfl|rfl|rfl|rfl|rfl) <;>
    refine ⟨?_,⟨_,rfl⟩⟩ <;> intro he <;>
    have e := congrArg (fun v : V => (v.getD (0,0)).2.val) he <;>
    norm_num [root,vx,va,vb,vw,vy] at e <;> omega

private lemma loopless_allArcs : ∀ a ∈ allArcs, a.1 ≠ a.2 := by
  intro a h
  obtain ⟨_,_,ha⟩ := Finset.mem_biUnion.mp h
  exact (copyHead ha).1

private lemma indeg_allArcs_le_two (v : V) :
    (allArcs.filter (fun a => a.2 = v)).card ≤ 2 := by
  let c := (v.getD (0,0)).1
  have hsub : allArcs.filter (fun a => a.2 = v) ⊆ (copyArcs c).filter (fun a => a.2 = v) := by
    intro a ha
    obtain ⟨h,hv⟩ := Finset.mem_filter.mp ha
    obtain ⟨d,_,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j,hj⟩ := (copyHead h).2
    have hd : c = d := by unfold c;rw [← hv,hj];rfl
    rw [hd];exact Finset.mem_filter.mpr ⟨h,hv⟩
  have count : ∀ (c : Fin 6) (j : Fin 12),
      ((copyArcs c).filter (fun a => a.2 = some (c,j))).card ≤ 2 := by decide +kernel
  apply (Finset.card_le_card hsub).trans
  cases v with
  | none =>
    rw [show (copyArcs c).filter (fun a => a.2 = none) = ∅ by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨h,hv⟩ := Finset.mem_filter.mp ha
      obtain ⟨_,e⟩ := (copyHead h).2
      simp [e] at hv]
    simp
  | some v => exact count v.1 v.2

private lemma glue_excess_le {α : Type*} [DecidableEq α] (S U₁ U₂ : Finset α)
    (hinter : (U₁ ∩ U₂).card ≤ 1) :
    ((S ∩ U₁).card - 1) + ((S ∩ U₂).card - 1) ≤ (S ∩ (U₁ ∪ U₂)).card - 1 := by
  have hsub1 : S ∩ U₁ ⊆ S ∩ (U₁ ∪ U₂) := Finset.inter_subset_inter_left Finset.subset_union_left
  have hsub2 : S ∩ U₂ ⊆ S ∩ (U₁ ∪ U₂) := Finset.inter_subset_inter_left Finset.subset_union_right
  have hc1 := Finset.card_le_card hsub1
  have hc2 := Finset.card_le_card hsub2
  have hunion : (S ∩ U₁) ∪ (S ∩ U₂) = S ∩ (U₁ ∪ U₂) := (Finset.inter_union_distrib_left S U₁ U₂).symm
  have hint : (S ∩ U₁) ∩ (S ∩ U₂) ⊆ U₁ ∩ U₂ := by
    intro x hx
    simp only [Finset.mem_inter] at hx ⊢
    exact ⟨hx.1.2, hx.2.2⟩
  have hci : ((S ∩ U₁) ∩ (S ∩ U₂)).card ≤ 1 := (Finset.card_le_card hint).trans hinter
  have hcard := Finset.card_union_add_card_inter (S ∩ U₁) (S ∩ U₂)
  rw [hunion] at hcard
  omega

private lemma glue_density_union {A₁ A₂ : Finset (V × V)} {U₁ U₂ S : Finset V}
    (hinter : (U₁ ∩ U₂).card ≤ 1)
    (h1 : 3 * (A₁.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤ 5 * ((S ∩ U₁).card - 1))
    (h2 : 3 * (A₂.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤ 5 * ((S ∩ U₂).card - 1)) :
    3 * ((A₁ ∪ A₂).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      5 * ((S ∩ (U₁ ∪ U₂)).card - 1) := by
  rw [Finset.filter_union]
  have hc := Finset.card_union_le (A₁.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S))
      (A₂.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S))
  have := glue_excess_le S U₁ U₂ hinter
  omega

private lemma density_diamond (c : Fin 6) (j : Fin 2) (S : Finset V) :
    3 * ((diamondArcs c j).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      5 * ((S ∩ diamondVerts c j).card - 1) := by
  have distinct : ∀ (c : Fin 6) (j : Fin 2),
      vx c ≠ va c j ∧ vx c ≠ vb c j ∧ vx c ≠ vy c j ∧
      va c j ≠ vb c j ∧ va c j ≠ vy c j ∧ vb c j ≠ vy c j := by decide +kernel
  obtain ⟨hxa,hxb,hxy,hab,hay,hby⟩ := distinct c j
  have hdv : S ∩ diamondVerts c j = (diamondVerts c j).filter (fun v => v ∈ S) := by
    ext v; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
  rw [hdv]
  simp only [diamondArcs, diamondVerts, Finset.filter_insert, Finset.filter_singleton]
  by_cases hx : vx c ∈ S <;> by_cases ha : va c j ∈ S <;>
    by_cases hb : vb c j ∈ S <;> by_cases hy : vy c j ∈ S <;>
    simp [hx, ha, hb, hy, hxa, hxb, hxy, hab, hay, hby]

set_option maxHeartbeats 900000 in
private lemma density_sinkBlock (c : Fin 6) (S : Finset V) :
    3 * ((sinkBlockArcs c).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      5 * ((S ∩ sinkVerts c).card - 1) := by
  let W := Finset.univ.image (vw c)
  let E (u : V) := W.image (u, ·)
  let T := W.filter (· ∈ S)
  have hT : T.card ≤ 5 :=
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  have count (u : V) : ((E u).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      if u ∈ S then T.card else 0 := by
    unfold E
    rw [Finset.filter_image]
    by_cases h : u ∈ S
    · simp only [h,true_and,if_true]
      exact Finset.card_image_le
    · simp [h]
  have he : sinkBlockArcs c = E root ∪ E (vx c) := by
    simp [sinkBlockArcs,E,W,Finset.image_image,Function.comp_def]
  have hv : S ∩ sinkVerts c = (insert root (insert (vx c) W)).filter (· ∈ S) := by
    ext v
    simp only [sinkVerts,W,Finset.mem_inter,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_filter,or_assoc,and_comm]
  have hr : root ∉ T := by simp [T,W,root,vw]
  have hx : vx c ∉ T := by
    intro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    have e' := congrArg (fun v : V => (v.getD (0,0)).2.val) e
    simp [vw,vx] at e'
  have hne : root ≠ vx c := by simp [root,vx]
  rw [he, Finset.filter_union,hv,Finset.filter_insert,Finset.filter_insert]
  apply le_trans (Nat.mul_le_mul_left _ (Finset.card_union_le _ _))
  apply le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add (count root) (count (vx c))))
  change _ ≤ 5 * ((if root ∈ S then insert root (if vx c ∈ S then insert (vx c) T else T)
    else if vx c ∈ S then insert (vx c) T else T).card - 1)
  split_ifs <;> simp [hr,hx,hne] <;> omega

private lemma density_copy (c : Fin 6) (S : Finset V) :
    3 * ((copyArcs c).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      5 * ((S ∩ copyVerts c).card - 1) := by
  have overlaps : ∀ c : Fin 6, (sinkVerts c ∩ diamondVerts c 0).card ≤ 1 ∧
      ((sinkVerts c ∪ diamondVerts c 0) ∩ diamondVerts c 1).card ≤ 1 := by decide +kernel
  obtain ⟨hint1,hint2⟩ := overlaps c
  have h12 := glue_density_union hint1 (density_sinkBlock c S) (density_diamond c 0 S)
  exact glue_density_union hint2 h12 (density_diamond c 1 S)

private lemma mem_copyVerts_eq_or_root {c : Fin 6} {v : V} (hv : v ∈ copyVerts c) :
    v = root ∨ ∃ j : Fin 12, v = some (c, j) := by
  simp only [copyVerts, sinkVerts, diamondVerts, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hv
  rcases hv with (((rfl | rfl) | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl) <;>
    first | exact .inl rfl | exact .inr ⟨_,rfl⟩

private lemma density_biUnion (I : Finset (Fin 6)) (S : Finset V) :
    3 * ((I.biUnion copyArcs).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      5 * ((S ∩ I.biUnion copyVerts).card - 1) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert c I hc ih =>
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
    have hint : (copyVerts c ∩ I.biUnion copyVerts).card ≤ 1 := by
      have hsub : copyVerts c ∩ I.biUnion copyVerts ⊆ {root} := by
        intro v hv
        simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_singleton] at hv ⊢
        rcases hv with ⟨h1, c', hc', h2⟩
        rcases mem_copyVerts_eq_or_root h1 with rfl | ⟨j1, rfl⟩
        · rfl
        · rcases mem_copyVerts_eq_or_root h2 with h | ⟨j2, h⟩
          · simp [root] at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact False.elim (hc (h.1 ▸ hc'))
      exact (Finset.card_le_card hsub).trans (by simp)
    exact glue_density_union hint (density_copy c S) ih

private lemma density_allArcs (S : Finset V) (hS : 1 < S.card) :
    (((allArcs.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card : ℚ) ≤
      ((1 : ℚ) + ((5 : ℚ) - 1) / ((5 : ℚ) + 1)) * ((S.card : ℚ) - 1)) := by
  have hnat : 3 * (allArcs.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤ 5 * (S.card - 1) := by
    have h1 := density_biUnion Finset.univ S
    have hsub : S ∩ Finset.univ.biUnion copyVerts ⊆ S := Finset.inter_subset_left
    have hc := Finset.card_le_card hsub
    exact h1.trans (Nat.mul_le_mul_left 5 (Nat.sub_le_sub_right hc 1))
  have hq : (3 : ℚ) * ((allArcs.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card : ℚ) ≤
      (5 : ℚ) * ((S.card : ℚ) - 1) := by
    have hcast : ((3 * (allArcs.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card : ℕ) : ℚ) ≤
        ((5 * (S.card - 1) : ℕ) : ℚ) := Nat.cast_le.mpr hnat
    have hS1 : (1 : ℕ) ≤ S.card := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hS1, Nat.cast_ofNat, Nat.cast_ofNat,
      Nat.cast_one] at hcast
    exact hcast
  linarith

private lemma mem_allArcs_of_copy (c : Fin 6) {a : V × V} (ha : a ∈ copyArcs c) : a ∈ allArcs :=
  Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, ha⟩

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma two_in_arcs_ne_color {f : V × V → Fin 2} {i : Fin 2}
    (hb : IsBranching (allArcs.filter (fun a => f a = i)))
    {u₁ u₂ v : V} (hne : u₁ ≠ u₂)
    (h1 : (u₁, v) ∈ allArcs) (h2 : (u₂, v) ∈ allArcs)
    (hf1 : f (u₁, v) = i) (hf2 : f (u₂, v) = i) : False := by
  have hle := Finset.card_le_one.mp (hb.1 v)
  exact hne (congrArg Prod.fst (hle (u₁,v)
    (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1,hf1⟩,rfl⟩) (u₂,v)
    (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2,hf2⟩,rfl⟩)))

private lemma diamond_forces_back_arc {f : V × V → Fin 2}
    (hb0 : IsBranching (allArcs.filter (fun a => f a = 0)))
    (hb1 : IsBranching (allArcs.filter (fun a => f a = 1)))
    (c : Fin 6) (j : Fin 2)
    (hxa : f (vx c, va c j) = 0) (hxb : f (vx c, vb c j) = 0) :
    f (vy c j, vx c) = 1 := by
  have all :
      (vx c,va c j) ∈ copyArcs c ∧ (vx c,vb c j) ∈ copyArcs c ∧
      (va c j,vy c j) ∈ copyArcs c ∧ (vb c j,vy c j) ∈ copyArcs c ∧
      (vy c j,vx c) ∈ copyArcs c ∧ va c j ≠ vb c j := by
    fin_cases j <;> simp [copyArcs,diamondArcs,va,vb,Fin.ext_iff]
  obtain ⟨e1,e2,e3,e4,e5,hab⟩ := all
  have hxa' := mem_allArcs_of_copy c e1
  have hxb' := mem_allArcs_of_copy c e2
  have ha := mem_allArcs_of_copy c e3
  have hb := mem_allArcs_of_copy c e4
  have hy := mem_allArcs_of_copy c e5
  by_contra hn
  have hy0 := (fin2_eq_zero_or_one _).resolve_right hn
  have force (u : V) (hx : (vx c,u) ∈ allArcs) (hu : (u,vy c j) ∈ allArcs)
      (h : f (vx c,u) = 0) : f (u,vy c j) = 1 := by
    refine (fin2_eq_zero_or_one _).resolve_left fun he => hb0.2 (vx c) ?_
    exact .head (Finset.mem_filter.mpr ⟨hx,h⟩)
      (.head (Finset.mem_filter.mpr ⟨hu,he⟩) (.single (Finset.mem_filter.mpr ⟨hy,hy0⟩)))
  exact two_in_arcs_ne_color hb1 hab ha hb (force _ hxa' ha hxa) (force _ hxb' hb hxb)

private lemma copy_forces_root_out {f : V × V → Fin 2}
    (hb0 : IsBranching (allArcs.filter (fun a => f a = 0)))
    (hb1 : IsBranching (allArcs.filter (fun a => f a = 1)))
    (hout : ∀ v, (allArcs.filter (fun a => f a = 1 ∧ a.1 = v)).card ≤ 5)
    (c : Fin 6) :
    ∃ i : Fin 5, f (root, vw c i) = 1 := by
  by_contra hno
  simp only [not_exists] at hno
  have hroot0 : ∀ i : Fin 5, f (root, vw c i) = 0 := fun i => by
    rcases fin2_eq_zero_or_one (f (root, vw c i)) with h | h
    · exact h
    · exact False.elim (hno i h)
  have hxw1 : ∀ i : Fin 5, f (vx c, vw c i) = 1 := fun i => by
    have hmem_r : (root, vw c i) ∈ allArcs :=
      mem_allArcs_of_copy c (by simp [copyArcs, sinkBlockArcs])
    have hmem_x : (vx c, vw c i) ∈ allArcs :=
      mem_allArcs_of_copy c (by simp [copyArcs, sinkBlockArcs])
    have hne_rx : root ≠ vx c := by simp [root, vx]
    rcases fin2_eq_zero_or_one (f (vx c, vw c i)) with h | h
    · exact False.elim (two_in_arcs_ne_color hb0 hne_rx hmem_r hmem_x (hroot0 i) h)
    · exact h
  let W_arcs : Finset (V × V) := Finset.univ.image (fun i : Fin 5 => (vx c, vw c i))
  have hW_card : W_arcs.card = 5 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ h
      exact vw_inj (congrArg Prod.snd h)
  have hW_sub : W_arcs ⊆ allArcs.filter (fun a => f a = 1 ∧ a.1 = vx c) := by
    intro a ha
    simp only [W_arcs, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨i, rfl⟩
    refine Finset.mem_filter.mpr ⟨mem_allArcs_of_copy c (by simp [copyArcs, sinkBlockArcs]),
      hxw1 i, rfl⟩
  have heq := Finset.eq_of_subset_of_card_le hW_sub ((hout (vx c)).trans hW_card.ge)
  have back (j : Fin 2) : f (vy c j, vx c) = 1 := by
    have outside :
        (vx c,va c j) ∈ copyArcs c ∧ (vx c,vb c j) ∈ copyArcs c ∧
        (va c j ∉ Finset.univ.image (vw c)) ∧ vb c j ∉ Finset.univ.image (vw c) := by
      fin_cases j <;> simp [copyArcs,diamondArcs,va,vb,vw,Fin.ext_iff] <;>
        constructor <;> intro i <;> omega
    obtain ⟨ha,hb,ha',hb'⟩ := outside
    have zero (u : V) (hu : (vx c,u) ∈ allArcs) (hn : u ∉ Finset.univ.image (vw c)) :
        f (vx c,u) = 0 := by
      refine (fin2_eq_zero_or_one _).resolve_right fun h => hn ?_
      have hw : (vx c,u) ∈ W_arcs := by rw [heq];exact Finset.mem_filter.mpr ⟨hu,h,rfl⟩
      obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hw
      exact Finset.mem_image.mpr ⟨i,hi,congrArg Prod.snd e⟩
    exact diamond_forces_back_arc hb0 hb1 c j (zero _ (mem_allArcs_of_copy c ha) ha') (zero _ (mem_allArcs_of_copy c hb) hb')
  have hyne : vy c 0 ≠ vy c 1 := by simp [vy, Fin.ext_iff]
  exact two_in_arcs_ne_color hb1 hyne
    (mem_allArcs_of_copy c (by simp [copyArcs, diamondArcs]))
    (mem_allArcs_of_copy c (by simp [copyArcs, diamondArcs]))
    (back 0) (back 1)

end OMA.P_arxiv_2201_10791

open OMA.P_arxiv_2201_10791 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2201_10791.main) := by
  intro hmain
  have hres := hmain 1 5 (by decide) (by decide) V
    allArcs
    loopless_allArcs
    density_allArcs
    indeg_allArcs_le_two
  rcases hres with ⟨f, hbr, hout⟩
  have hb0 := hbr 0
  have hb1 := hbr 1
  have hout' : ∀ v, (allArcs.filter
      (fun a => f a = 1 ∧ a.1 = v)).card ≤ 5 := fun v => by
    simpa [Fin.last] using hout v
  have hex : ∀ c : Fin 6, ∃ i : Fin 5,
      f (root, vw c i) = 1 :=
    copy_forces_root_out hb0 hb1 hout'
  choose g hg using hex
  let chosen : Finset (V × V) :=
    Finset.univ.image (fun c : Fin 6 =>
      (root, vw c (g c)))
  have hcard6 : chosen.card = 6 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro c₁ c₂ h
      simp only [Prod.mk.injEq, vw, Option.some.injEq] at h
      exact h.2.1
  have hsub : chosen ⊆ allArcs.filter
      (fun a => f a = 1 ∧ a.1 = root) := by
    intro a ha
    simp only [chosen, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨c, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, hg c, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, by
      simp [copyArcs, sinkBlockArcs]⟩
  have hle := (Finset.card_le_card hsub).trans (hout' root)
  omega
