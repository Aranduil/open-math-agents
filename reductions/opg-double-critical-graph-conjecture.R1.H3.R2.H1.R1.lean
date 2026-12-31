import OMAReductions.R_opg_double_critical_graph_conjecture_R1_H3_R2

-- Credit: @kumagi
-- Source: Open Problem Garden, double-critical graph conjecture
-- Edge-deletion coloring and common-neighbor argument adapted from @zxcipo753 (#290939).
/-!
Delete one tight vertex. All but at most four of its neighbors have
unique colors within the neighborhood. Each such neighbor belongs to
a stable set, and any two are linked inside the union of their two sets.
Thus disjoint pairs can be connected simultaneously by vertex-disjoint
paths with interiors outside the closed neighborhood.
-/
namespace OMA.R_opg_double_critical_graph_conjecture_R1_H3_R2_H1_R1

open SimpleGraph Finset OMA.S_opg_double_critical_graph_conjecture
open scoped Classical

/-- A vertex-deletion Kempe lemma, independent of double-criticality. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (k : ℕ) (x : V) (f : V → Option (Fin k)),
    G.chromaticNumber = ↑(k+2) →
    (∀ a b, a ≠ x → b ≠ x → G.Adj a b → f a ≠ f b) →
    ∀ u v : V, G.Adj x u → G.Adj x v →
    (∀ z, G.Adj x z → f z = f u → z = u) →
    (∀ z, G.Adj x z → f z = f v → z = v) →
    let S := {z | z ≠ x ∧ (f z = f u ∨ f z = f v)}
    ∃ hu : u ∈ S, ∃ hv : v ∈ S, (G.induce S).Reachable ⟨u,hu⟩ ⟨v,hv⟩

/-- The remaining case requires linked stable sets for every prescribed
neighbor and triangles through every exterior edge. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), 4 ≤ k →
    IsDoubleCritical G → G.chromaticNumber = ↑(k+2) →
    (∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ k) →
    (∀ x, k+3 ≤ (univ.filter (G.Adj x)).card) →
    (∃ x, (univ.filter (G.Adj x)).card = k+3) →
    (∀ x, (univ.filter (G.Adj x)).card = k+3 →
      (∀ a, a ≠ x → ¬ G.Adj x a → ∃ b, b ≠ x ∧ ¬ G.Adj x b ∧ G.Adj a b) ∧
      (∀ a b, a ≠ x → b ≠ x → ¬ G.Adj x a → ¬ G.Adj x b → G.Adj a b →
        ∃ c, c ≠ x ∧ ¬ G.Adj x c ∧ G.Adj a c ∧ G.Adj b c) ∧
      7 ≤ ((univ.filter (G.Adj x)).filter fun y => k+4 ≤ (univ.filter (G.Adj y)).card).card ∧
      ∀ y, G.Adj x y →
        let M := ((univ.filter (G.Adj x)).erase y).filter fun z => ¬ G.Adj y z
        (M.Nonempty → M.card = 2 ∧ k+4 ≤ (univ.filter (G.Adj y)).card) ∧
        ∃ (B : Finset V) (D : V → Set V), k ≤ B.card + 1 ∧ y ∈ B ∧ D y = {y} ∧
          (M.Nonempty → ∀ u, G.Adj x u → G.Adj y u →
            (∀ w ∈ M, G.Adj u w) → u ∈ B) ∧
          (∀ u ∈ B, G.Adj x u ∧ u ∈ D u ∧
            (∀ a ∈ D u, a ≠ x ∧ (G.Adj x a → a = u)) ∧
            ∀ a ∈ D u, ∀ b ∈ D u, ¬ G.Adj a b) ∧
          (∀ u ∈ B, ∀ v ∈ B, u ≠ v → Disjoint (D u) (D v)) ∧
          ∀ u ∈ B, ∀ v ∈ B,
            ∃ hu : u ∈ D u ∪ D v, ∃ hv : v ∈ D u ∪ D v,
              (G.induce (D u ∪ D v)).Reachable ⟨u, hu⟩ ⟨v, hv⟩) → False

variable {V : Type} {G : SimpleGraph V} {k : ℕ} {x y : V}

private lemma paint (dc : IsDoubleCritical G) (hk : 0 < k)
    (chi : G.chromaticNumber = ↑(k + 2)) (e : G.Adj x y) :
    ∃ f : V → Fin k, ∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → G.Adj a b → f a ≠ f b := by
  let T := ({x,y} : Set V)ᶜ
  have h : (G.induce T).chromaticNumber ≤ ↑k := by
    apply (ENat.add_le_add_iff_right (by norm_num : (2 : ℕ∞) ≠ ⊤)).mp
    rw [dc.2 x y e, chi]
    simp
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp h
  let f (v : V) := if hv : v ∈ T then c ⟨v,hv⟩ else (⟨0,hk⟩ : Fin k)
  refine ⟨f, ?_⟩
  intro a b ax ay bx by' ab
  have ha : a ∈ T := by simp [T, ax, ay]
  have hb : b ∈ T := by simp [T, bx, by']
  simpa only [f, dif_pos ha, dif_pos hb] using
    c.valid (show (G.induce T).Adj ⟨a,ha⟩ ⟨b,hb⟩ from ab)

/-- A recoloring that saves a color must leave a conflict on the new class. -/
private lemma conflict (chi : G.chromaticNumber = ↑(k + 2))
    (J : V → Prop) (g : V → Fin k)
    (ok : ∀ a b, ¬ J a → ¬ J b → G.Adj a b → g a ≠ g b) :
    ∃ a b, J a ∧ J b ∧ G.Adj a b := by
  by_contra bad
  let c (a : V) : Option (Fin k) := if J a then none else some (g a)
  have valid {a b : V} (e : G.Adj a b) : c a ≠ c b := by
    by_cases ha : J a <;> by_cases hb : J b
    · exact (bad ⟨a,b,ha,hb,e⟩).elim
    · simp [c,ha,hb]
    · simp [c,ha,hb]
    · simp [c,ha,hb,ok a b ha hb e]
  have h := (Coloring.mk c valid).colorable.chromaticNumber_le
  rw [chi, ENat.natCast_le_natCast, Fintype.card_option, Fintype.card_fin] at h
  omega

private lemma common (chi : G.chromaticNumber = ↑(k + 2))
    (e : G.Adj x y) {f : V → Fin k} (hf : ∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → G.Adj a b → f a ≠ f b) (i : Fin k) :
    ∃ a, G.Adj x a ∧ G.Adj y a ∧ f a = i := by
  let J (a : V) := a = y ∨ (G.Adj x a ∧ f a = i)
  let g (a : V) := if a = x then i else f a
  have ok (a b : V) (ha : ¬ J a) (hb : ¬ J b) (ab : G.Adj a b) : g a ≠ g b := by
    have ay : a ≠ y := fun h => ha (.inl h)
    have by' : b ≠ y := fun h => hb (.inl h)
    by_cases ax : a = x
    · subst a
      simp only [g, if_pos rfl, if_neg ab.ne']
      exact fun h => hb (.inr ⟨ab,h.symm⟩)
    by_cases bx : b = x
    · subst b
      simp only [g, if_pos rfl, if_neg ax]
      exact fun h => ha (.inr ⟨ab.symm,h⟩)
    simpa only [g, if_neg ax, if_neg bx] using hf a b ax ay bx by' ab
  obtain ⟨a,b,ha,hb,ab⟩ := conflict chi J g ok
  rcases ha with rfl | ⟨xa,ai⟩ <;> rcases hb with rfl | ⟨xb,bi⟩
  · exact (ab.ne rfl).elim
  · exact ⟨b,xb,ab,bi⟩
  · exact ⟨a,xa,ab.symm,ai⟩
  · by_cases ay : a = y
    · exact ⟨b,xb,ay ▸ ab,bi⟩
    by_cases by' : b = y
    · exact ⟨a,xa,by' ▸ ab.symm,ai⟩
    exact (hf a b xa.ne' ay xb.ne' by' ab (ai.trans bi.symm)).elim

theorem kempe : H1 := by
  intro V G k x f chi good u v xu xv su sv S
  have hu : u ∈ S := ⟨xu.ne', Or.inl rfl⟩
  have hv : v ∈ S := ⟨xv.ne', Or.inr rfl⟩
  refine ⟨hu, hv, ?_⟩
  by_contra bad
  let R := fun a => ∃ ha : a ∈ S, (G.induce S).Reachable ⟨u,hu⟩ ⟨a,ha⟩
  have ru : R u := ⟨hu, .rfl⟩
  have nv : ¬ R v := fun ⟨_, h⟩ => bad h
  let σ := Equiv.swap (f u) (f v)
  let g := fun a => if R a then σ (f a) else f a
  have cross (a b : V) (ha : R a) (hb : ¬ R b) (bx : b ≠ x)
      (ab : G.Adj a b) : σ (f b) = f b := by
    have notin : b ∉ S := by
      intro h
      obtain ⟨ha', path⟩ := ha
      have e : (G.induce S).Adj ⟨a,ha'⟩ ⟨b,h⟩ := ab
      exact hb ⟨h, path.trans e.reachable⟩
    exact Equiv.swap_apply_of_ne_of_ne (fun e => notin ⟨bx, Or.inl e⟩)
      (fun e => notin ⟨bx, Or.inr e⟩)
  have safe (a b : V) (ax : a ≠ x) (bx : b ≠ x) (ab : G.Adj a b) :
      g a ≠ g b := by
    have h := good a b ax bx ab
    unfold g
    split_ifs with ha hb hb
    · exact σ.injective.ne h
    · rw [← cross a b ha hb bx ab]
      exact σ.injective.ne h
    · rw [← cross b a hb ha ax ab.symm]
      exact σ.injective.ne h
    · exact h
  have free (a : V) (ha : G.Adj x a) : g a ≠ f u := by
    unfold g
    split
    · next h =>
      intro e
      have eq : f a = f v := σ.injective (e.trans (Equiv.swap_apply_right _ _).symm)
      exact nv (sv a ha eq ▸ h)
    · next h => exact fun e => h ((su a ha e).symm ▸ ru)
  let c := fun a => if a = x then f u else g a
  have valid {a b : V} (ab : G.Adj a b) : c a ≠ c b := by
    by_cases ha : a = x
    · subst a
      simpa only [c, if_pos rfl, if_neg ab.ne'] using (free b ab).symm
    by_cases hb : b = x
    · subst b
      simpa only [c, if_pos rfl, if_neg ha] using free a ab.symm
    simpa only [c, if_neg ha, if_neg hb] using safe a b ha hb ab
  have h := (Coloring.mk c valid).colorable.chromaticNumber_le
  rw [chi, ENat.natCast_le_natCast, Fintype.card_option, Fintype.card_fin] at h
  omega

lemma single_count [Fintype V] {C : Type} [Fintype C] [DecidableEq C] (N : Finset V) (f : V → C)
    (surj : ∀ c, ∃ u ∈ N, f u = c) :
    2 * Fintype.card C ≤ N.card +
      (N.filter fun u => ∀ z ∈ N, f z = f u → z = u).card := by
  let B := N.filter fun u => ∀ z ∈ N, f z = f u → z = u
  have count (A : Finset V) : ∑ c : C, (A.filter fun z => f z = c).card = A.card := by
    simpa using sum_fiberwise A f (fun _ => (1 : ℕ))
  calc
    _ = ∑ _c : C, 2 := by simp [mul_comm]
    _ ≤ ∑ c : C, ((N.filter fun z => f z = c).card +
        (B.filter fun z => f z = c).card) := by
      refine sum_le_sum fun c _ => ?_
      obtain ⟨u, hu, he⟩ := surj c
      have h : u ∈ N.filter (fun z => f z = c) := mem_filter.mpr ⟨hu, he⟩
      by_cases hs : ∀ z ∈ N, f z = f u → z = u
      · have hb : u ∈ B.filter (fun z => f z = c) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨hu,hs⟩,he⟩
        exact Nat.add_le_add (card_pos.mpr ⟨u,h⟩) (card_pos.mpr ⟨u,hb⟩)
      · push Not at hs
        obtain ⟨z, hz, eq, ne⟩ := hs
        have h₂ := one_lt_card.mpr ⟨z, mem_filter.mpr ⟨hz, eq.trans he⟩, u, h, ne⟩
        exact h₂.trans_le (Nat.le_add_right _ _)
    _ = _ := by rw [sum_add_distrib, count, count]

lemma outside (dc : IsDoubleCritical G) (hk : 0 < k)
    (chi : G.chromaticNumber = ↑(k+2)) {a b : V} (ax : a ≠ x) (bx : b ≠ x)
    (na : ¬ G.Adj x a) (ab : G.Adj a b) :
    ∃ c, c ≠ x ∧ ¬ G.Adj x c ∧ G.Adj a c ∧ G.Adj b c := by
  obtain ⟨f,hf⟩ := paint dc hk chi ab
  obtain ⟨c,ac,bc,he⟩ := common chi ab hf (f x)
  exact ⟨c, fun h => na (h ▸ ac.symm), fun xc =>
    hf c x ac.ne' bc.ne' ax.symm bx.symm xc.symm he, ac, bc⟩

theorem main : H1 → H2 → OMA.R_opg_double_critical_graph_conjecture_R1_H3_R2.H1 := by
  intro hkmp h₂ V _ G k hk dc chi cl deg ex localH
  have pos : 0 < k := by omega
  refine h₂ V G k hk dc chi cl deg ex ?_
  intro x tight
  obtain ⟨seven, loc⟩ := localH x tight
  refine ⟨?_, ?_, seven, ?_⟩
  · intro a ax na
    have hpos : 0 < (univ.filter (G.Adj a)).card := pos.trans_le (by
      have := deg a
      omega)
    obtain ⟨b,hb⟩ := card_pos.mp hpos
    have ab := (mem_filter.mp hb).2
    have bx : b ≠ x := fun h => na (h ▸ ab.symm)
    obtain ⟨c,cx,nc,ac,_⟩ := outside dc pos chi ax bx na ab
    exact ⟨c,cx,nc,ac⟩
  · intro a b ax bx na _ ab
    exact outside dc pos chi ax bx na ab
  intro y xy M
  refine ⟨loc y xy, ?_⟩
  obtain ⟨g,hg⟩ := paint dc pos chi xy
  let f : V → Option (Fin k) := fun a => if a = y then none else some (g a)
  have proper (a b : V) (ax : a ≠ x) (bx : b ≠ x) (ab : G.Adj a b) :
      f a ≠ f b := by
    by_cases ay : a = y
    · subst a
      simp [f, ab.ne']
    by_cases by' : b = y
    · subst b
      simp [f, ay]
    simp [f, ay, by', hg a b ax ay bx by' ab]
  let N := univ.filter (G.Adj x)
  have adj (a : V) : a ∈ N ↔ G.Adj x a := by simp [N]
  have surj (c : Option (Fin k)) : ∃ u ∈ N, f u = c := by
    cases c with
    | none => exact ⟨y, (adj y).mpr xy, by simp [f]⟩
    | some i =>
      obtain ⟨a,xa,ya,h⟩ := common chi xy hg i
      exact ⟨a, (adj _).mpr xa, by simp [f, ya.ne', h]⟩
  let B := N.filter fun u => ∀ z ∈ N, f z = f u → z = u
  let D := fun u => {a | a ≠ x ∧ f a = f u}
  have near (u : V) (hu : u ∈ B) : G.Adj x u := (adj _).mp (mem_filter.mp hu).1
  have single (u : V) (hu : u ∈ B) (a : V) (xa : G.Adj x a) (eq : f a = f u) :
      a = u := (mem_filter.mp hu).2 a ((adj a).mpr xa) eq
  have solo (a : V) : f a = f y → a = y := by
    by_cases h : a = y <;> simp [f,h]
  refine ⟨B,D,?_,?_,?_,?_,?_,?_,?_⟩
  · have h : 2 * Fintype.card (Option (Fin k)) ≤ N.card + B.card := single_count N f surj
    rw [Fintype.card_option, Fintype.card_fin, show N.card = k+3 from tight] at h
    omega
  · exact mem_filter.mpr ⟨(adj y).mpr xy, fun z _ => solo z⟩
  · exact Set.ext fun a => ⟨fun h => solo a h.2, fun h => by
      change a = y at h
      subst a
      exact ⟨xy.ne',rfl⟩⟩
  · intro active u xu yu all
    have hm : M.card = 2 := (loc y xy active).1
    have sub : M ⊆ N := fun a h => (mem_erase.mp (mem_filter.mp h).1).2
    have hcard : (N \ M).card = k+1 := by
      rw [card_sdiff_of_subset sub, show N.card = k+3 from tight, hm]
      omega
    have onto : (N \ M).image f = univ := by
      apply eq_univ_of_forall
      intro c
      cases c with
      | none =>
        refine mem_image.mpr ⟨y, mem_sdiff.mpr ⟨(adj y).mpr xy, ?_⟩, by simp [f]⟩
        exact fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      | some i =>
        obtain ⟨a,xa,ya,h⟩ := common chi xy hg i
        refine mem_image.mpr ⟨a, mem_sdiff.mpr ⟨(adj _).mpr xa, ?_⟩, by simp [f,ya.ne',h]⟩
        exact fun ha => (mem_filter.mp ha).2 ya
    have inj : Set.InjOn f (↑(N \ M) : Set V) :=
      card_image_iff.mp (by rw [onto, hcard, card_univ, Fintype.card_option, Fintype.card_fin])
    refine mem_filter.mpr ⟨(adj _).mpr xu, ?_⟩
    intro z hz eq
    have nz : z ∉ M := fun h =>
      proper u z xu.ne' ((adj z).mp hz).ne' (all z h) eq.symm
    exact inj (mem_sdiff.mpr ⟨hz,nz⟩) (mem_sdiff.mpr
      ⟨(adj _).mpr xu, fun h => (mem_filter.mp h).2 yu⟩) eq
  · intro u hu
    refine ⟨near u hu, ⟨(near u hu).ne',rfl⟩, fun a ha =>
      ⟨ha.1,fun xa => single u hu a xa ha.2⟩, ?_⟩
    intro a ha b hb ab
    exact proper a b ha.1 hb.1 ab (ha.2.trans hb.2.symm)
  · intro u hu v hv ne
    refine Set.disjoint_left.mpr fun a ha hb => ?_
    exact ne (single v hv u (near u hu) (ha.2.symm.trans hb.2))
  · intro u hu v hv
    have eq : D u ∪ D v = {z | z ≠ x ∧ (f z = f u ∨ f z = f v)} := by
      ext z
      simp only [D, Set.mem_union, Set.mem_ofPred_eq]
      tauto
    rw [eq]
    exact hkmp V G k x f chi proper u v (near u hu) (near v hv)
      (single u hu) (single v hv)

end OMA.R_opg_double_critical_graph_conjecture_R1_H3_R2_H1_R1
