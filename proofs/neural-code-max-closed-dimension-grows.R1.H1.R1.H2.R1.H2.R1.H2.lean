import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
-- The path reduction and the maximal-word pullback follow @yofabrick,
-- https://github.com/lefttosolve2/open-math-agents/blob/a7f6ea1cd06712f6c0b44907b5839b04dc5619d2/reductions/neural-code-max-closed-dimension-grows.R1.H1.R1.H2.R1.H2.R1.lean

/-!
# The path on five neurons

Relabel the neurons A, B, C, D, I in that order. Suppose the empty
word belongs to the code and I alone does not. The maximal words
through I are IAB, IAC, IBD. We prove that a closed convex realization
in any finite dimension gives one in dimension five.

An additional maximal word has a mask in {6,7,9,11,12,13,14,15},
where bit j represents neuron j. The suffix on F records the
additional masks, with 0 for no additions. K is a family of compulsory
patterns. Some cases also use a larger family L after a symmetry or
an extra case split. The proofs below establish each of these claims
directly from the geometry.

There are 35 possibilities, 22 up to reversal. For each we build
closed convex sets whose labels are allowed, with a place to realize
each required pattern by local cuts. The coordinates of a chart are
weights of the maximal words, except in the seven-maximum case where
there are five scores. The strict tests give room for the cuts.

The family with the additional maximum ABCD needs more work.
If ABC or ABD occurs, a chart suffices. Otherwise we either use five
closed halfplanes or restrict a given realization to an affine space
through a few witnesses. Connectedness forces further words there.
The number of remaining words determines how many spare coordinates
we need in order to add them by cutting small caps.
-/

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A connected set covered by disjoint alternatives must stay on the side it meets. -/
lemma oneSide {L P Q : Set E} (l : IsPreconnected L)
    (p : IsClosed P) (q : IsClosed Q) (cov : L ⊆ P ∪ Q)
    (ne : (L ∩ P).Nonempty) (dis : ∀ z ∈ L, z ∈ P → z ∈ Q → False) :
    L ⊆ P := by
  intro z hz
  rcases cov hz with hp | hq
  · exact hp
  obtain ⟨w, hl, h₁, h₂⟩ := isPreconnected_closed_iff.mp l P Q p q cov ne ⟨z,hz,hq⟩
  exact (dis w hl h₁ h₂).elim

/-- On leaving the overlap at a supporting point the entire half-open
segment must stay in the same part of the cover as the far endpoint. -/
lemma leave {S T P Q : Set E} {x u : E} {f : E →L[ℝ] ℝ}
    (s : Convex ℝ S) (p : IsClosed P) (q : IsClosed Q)
    (cov : S ⊆ T ∪ (P ∪ Q)) (dis : ∀ z ∈ S, z ∈ P → z ∈ Q → False)
    (xs : x ∈ S) (bound : IsMaxOn f (S ∩ T) x)
    (us : u ∈ S) (up : u ∈ P) (inc : f x < f u) : x ∈ P := by
  let g : ℝ → E := fun t => (1-t) • x + t • u
  have continuous_g : Continuous g := by unfold g; fun_prop
  let L := g '' Ioc (0:ℝ) 1
  have inside : ∀ z ∈ L, z ∈ S ∧ z ∉ T := by
    rintro _ ⟨t,ht,rfl⟩
    have h : g t ∈ S := s xs us (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
    refine ⟨h, fun h' => ?_⟩
    have le : f (g t) ≤ f x := bound (show g t ∈ S ∩ T from ⟨h,h'⟩)
    simp only [g,map_add,map_smul,smul_eq_mul] at le
    nlinarith [mul_pos ht.1 (sub_pos.mpr inc)]
  have sub : L ⊆ P :=
    oneSide (isPreconnected_Ioc.image g continuous_g.continuousOn) p q
      (fun z hz => (cov (inside z hz).1).resolve_left (inside z hz).2)
      ⟨u, ⟨1,⟨zero_lt_one,le_rfl⟩,by simp [g]⟩,up⟩
      (fun z hz => dis z (inside z hz).1)
  apply closure_minimal sub p
  apply image_closure_subset_closure_image continuous_g
  rw [closure_Ioc zero_ne_one]
  exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [g]⟩

lemma adjacent {X Y Z P Q : Set E}
    (cx : Convex ℝ X) (kx : IsCompact X) (cy : Convex ℝ Y) (ky : IsClosed Y)
    (cz : Convex ℝ Z) (kz : IsClosed Z) (kp : IsClosed P) (kq : IsClosed Q)
    (xy : (X ∩ Y).Nonempty) (xz : (X ∩ Z).Nonempty) (yz : (Y ∩ Z).Nonempty)
    (covX : X ⊆ Y ∪ ((P ∪ Z) ∪ Q)) (covY : Y ⊆ X ∪ ((Q ∪ Z) ∪ P))
    (noX : ∀ z ∈ X, z ∈ P ∪ Z → z ∈ Q → False)
    (noY : ∀ z ∈ Y, z ∈ Q ∪ Z → z ∈ P → False)
    (dis : Disjoint (X ∩ Y) Z) : False := by
  have k := kx.inter_right ky
  obtain ⟨f,r,t,lo,gap,hi⟩ :=
    geometric_hahn_banach_compact_closed (cx.inter cy) k cz kz dis
  obtain ⟨x,hx,mx⟩ := k.exists_isMaxOn xy f.continuous.continuousOn
  obtain ⟨u,hux,huz⟩ := xz
  obtain ⟨v,hvy,hvz⟩ := yz
  have side := leave cx (kp.union kz) kq covX noX hx.1 mx hux (Or.inr huz)
    ((lo x hx).trans (gap.trans (hi u huz)))
  have swap : IsMaxOn f (Y ∩ X) x := by rwa [inter_comm]
  have side' := leave cy (kq.union kz) kp covY noY hx.2 swap hvy (Or.inr hvz)
    ((lo x hx).trans (gap.trans (hi v hvz)))
  exact noY x hx.2 side' (side.resolve_right (disjoint_left.mp dis hx))

end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof

abbrev Word := Finset (Fin 5)
abbrev Family := Finset Word
abbrev Code := Set Word

def Maxima (C : Code) (F : Family) : Prop := ∀ s, s ∈ F ↔ Maximal (· ∈ C) s

lemma Maxima.holds {C : Code} {F : Family} (h : Maxima C F) : (F : Set Word) ⊆ C :=
  fun s hs => ((h s).mp hs).1

lemma Maxima.upper {C : Code} {F : Family} (h : Maxima C F) {s : Word} (hs : s ∈ C) :
    ∃ t ∈ F, s ⊆ t := by
  obtain ⟨t,le,ht⟩ := (Set.toFinite C).exists_le_maximal hs
  exact ⟨t,(h t).mpr ht,le⟩

lemma Maxima.anti {C : Code} {F : Family} (h : Maxima C F) :
    ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b := by
  intro a ha b hb sub
  exact Finset.Subset.antisymm sub (((h a).mp ha).2 (h.holds hb) sub)

def pull (p : Equiv.Perm (Fin 5)) (C : Code) : Code := {s | s.image p ∈ C}

lemma mem_perm (p : Equiv.Perm (Fin 5)) (s : Word) (j : Fin 5) :
    p j ∈ s.image p ↔ j ∈ s := by
  simp only [Finset.mem_image,p.injective.eq_iff,exists_eq_right]

lemma unperm (p : Equiv.Perm (Fin 5)) (s : Word) : (s.image p.symm).image p = s := by
  rw [Finset.image_image]
  simp [Function.comp_def]

lemma perm_max (p : Equiv.Perm (Fin 5)) (C : Code) (s : Word) :
    Maximal (· ∈ pull p C) s ↔ Maximal (· ∈ C) (s.image p) := by
  constructor
  · intro h
    refine ⟨h.1, fun t ht hst => ?_⟩
    have hm : t.image p.symm ∈ pull p C := by
      change (t.image p.symm).image p ∈ C
      rwa [unperm]
    have sub : s ⊆ t.image p.symm := (Finset.image_subset_image_iff p.injective).mp (by
      rwa [unperm])
    have back := (Finset.image_subset_image_iff p.injective).mpr (h.2 hm sub)
    rwa [unperm] at back
  · intro h
    refine ⟨h.1, fun t ht hst => ?_⟩
    exact (Finset.image_subset_image_iff p.injective).mp
      (h.2 ht ((Finset.image_subset_image_iff p.injective).mpr hst))

lemma perm_real (p : Equiv.Perm (Fin 5)) (C : Code) (d : ℕ) :
    RealizableIn C d ↔ RealizableIn (pull p C) d := by
  constructor
  · rintro ⟨U,hu,hg⟩
    refine ⟨fun j => U (p j), fun s => ?_, fun j => hg (p j)⟩
    change s.image p ∈ C ↔ _
    rw [hu]
    apply exists_congr
    intro x
    constructor
    · exact fun hx j => (hx (p j)).trans (mem_perm p s j)
    · intro hx i
      obtain ⟨j,rfl⟩ := p.surjective i
      exact (hx j).trans (mem_perm p s j).symm
  · rintro ⟨U,hu,hg⟩
    refine ⟨fun j => U (p.symm j), fun s => ?_, fun j => hg (p.symm j)⟩
    have step := hu (s.image p.symm)
    change (s.image p.symm).image p ∈ C ↔ _ at step
    rw [unperm] at step
    rw [step]
    apply exists_congr
    intro x
    constructor
    · exact fun hx j => (hx (p.symm j)).trans (mem_perm p.symm s j)
    · intro hx i
      obtain ⟨j,rfl⟩ := p.symm.surjective i
      exact (hx j).trans (mem_perm p.symm s j).symm

def path : Family := {{0,1,4},{0,2,4},{1,3,4}}
def others : Family :=
  {{1,2},{0,3},{2,3},{0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}}

lemma arrange (i : Fin 5) (e : Fin 4 ≃ ↥(Finset.univ.erase i)) :
    ∃ p : Equiv.Perm (Fin 5), p 4 = i ∧ ∀ j : Fin 4, p j.castSucc = (e j).1 := by
  let f : Fin 5 → Fin 5 := Fin.snoc (α := fun _ => Fin 5) (fun j => (e j).1) i
  have h (j : Fin 4) : f j.castSucc = (e j).1 := Fin.snoc_castSucc _ _ _
  have hi : f (Fin.last 4) = i := Fin.snoc_last _ _
  have onto : Function.Surjective f := by
    intro j
    by_cases hj : j = i
    · exact ⟨Fin.last 4,hi.trans hj.symm⟩
    obtain ⟨u,hu⟩ := e.surjective ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
    exact ⟨u.castSucc, (h u).trans (congrArg Subtype.val hu)⟩
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp onto),hi,h⟩

def up (s : Finset (Fin 4)) : Word := insert 4 (s.image Fin.castSucc)

lemma up_spec : ∀ s : Word, 4 ∈ s → ∃ u : Finset (Fin 4), up u = s := by
  decide +kernel

lemma up_path : ∀ u : Finset (Fin 4),
    up u ∈ path ↔ u ∈ ({{0,1},{0,2},{1,3}} : Finset (Finset (Fin 4))) := by
  decide +kernel

lemma allowed : ∀ s : Word, 4 ∉ s → (∀ u ∈ path, ¬ s ⊆ u) → s ∈ others := by
  decide +kernel

end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof

def Bound (F : Family) : Prop :=
  ∀ (C : Code), ∅ ∈ C → ({4} : Word) ∉ C → Maxima C F →
    ∀ d, RealizableIn C d → RealizableIn C 5

lemma moveBound {F G : Family} (p : Equiv.Perm (Fin 5)) (fix : p 4 = 4)
    (him : G.image (fun s => s.image p) = F) (h : Bound G) : Bound F := by
  intro C he miss mx d r
  apply (perm_real p C 5).mpr
  refine h _ (by change (∅ : Word).image p ∈ C; simpa) ?_ ?_ d ((perm_real p C d).mp r)
  · change ({4} : Word).image p ∉ C
    simpa [fix]
  · intro t
    rw [perm_max,← mx,← him,Finset.mem_image]
    constructor
    · intro ht
      exact ⟨t,ht,rfl⟩
    · rintro ⟨s,hs,hst⟩
      have e : s = t := Finset.Subset.antisymm
        ((Finset.image_subset_image_iff p.injective).mp (le_of_eq hst))
        ((Finset.image_subset_image_iff p.injective).mp (ge_of_eq hst))
      rwa [← e]

lemma path_reduction
    (all : ∀ G : Family, G ⊆ others →
      (∀ a ∈ G, ∀ b ∈ G, a ⊆ b → a = b) → Bound (path ∪ G)) :
    OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro n hn
  subst n
  intro C he _ _ i e miss profile d U code geo _
  obtain ⟨p,hp,cast⟩ := arrange i e
  let C' := pull p C
  let F : Family := Finset.univ.filter fun s => Maximal (· ∈ C') s
  have mf : Maxima C' F := fun s => by simp [F]
  have path_iff (s : Word) (hs : 4 ∈ s) : s ∈ F ↔ s ∈ path := by
    obtain ⟨t,rfl⟩ := up_spec s hs
    rw [mf, perm_max, up_path, ← profile, Finset.mem_filter]
    simp only [up,Finset.image_insert,Finset.image_image,Function.comp_def,hp,cast,
      Finset.mem_univ,true_and]
  have ph : path ⊆ F := fun s hs => (path_iff _ ((show ∀ t ∈ path, (4 : Fin 5) ∈ t
    by decide) s hs)).mpr hs
  have extra : F \ path ⊆ others := by
    intro s hs
    obtain ⟨hF,hp'⟩ := Finset.mem_sdiff.mp hs
    apply allowed s (fun hh => hp' ((path_iff _ hh).mp hF))
    intro u hu sub
    exact hp' ((mf.anti _ hF _ (ph hu) sub).symm ▸ hu)
  have my : ({4} : Word) ∉ C' := by
    change ({4} : Word).image p ∉ C
    simpa [hp]
  have eql : path ∪ (F \ path) = F := by
    ext t
    simp only [Finset.mem_union,Finset.mem_sdiff]
    exact ⟨fun h => h.elim (@ph t) And.left,fun h => or_iff_not_imp_left.mpr fun nh => ⟨h,nh⟩⟩
  have b := all (F \ path) extra (fun a ha b hb =>
    mf.anti a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1)
  rw [eql] at b
  refine ⟨5,by decide,(perm_real p C 5).mpr ?_⟩
  exact b C' (by change (∅ : Word).image p ∈ C; simpa) my mf d
    ((perm_real p C d).mp ⟨U,code,geo⟩)

end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof

-- This connected-slice version extends the ray lemma of PR 405286.
private lemma ray_closed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {T : Set E} (hT : IsClosed T) :
    IsClosed {y : E | ∃ z ∈ segment ℝ x y, z ∈ T} := by
  let f : E × Icc (0:ℝ) 1 → E := fun p => AffineMap.lineMap x p.1 p.2.val
  have hf : Continuous f := by
    simp only [f, AffineMap.lineMap_apply_module]
    fun_prop
  have h : {y : E | ∃ z ∈ segment ℝ x y, z ∈ T} = Prod.fst '' (f ⁻¹' T) := by
    ext y
    simp only [mem_ofPred_eq, segment_eq_image_lineMap]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hm⟩
      exact ⟨(y, ⟨t, ht⟩), hm, rfl⟩
    · rintro ⟨⟨z, t⟩, hm, rfl⟩
      exact ⟨_, ⟨t.val, t.property, rfl⟩, hm⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ (hT.preimage hf)

private lemma earlier_hit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {A : Set E} (hA : Convex ℝ A) (hx : x ∈ A)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : AffineMap.lineMap x y t ∈ A) :
    AffineMap.lineMap x y s ∈ A := by
  let f : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have h : f s ∈ f '' segment ℝ 0 t :=
    mem_image_of_mem f (by rw [segment_eq_Icc (hs.trans hst)]; exact ⟨hs, hst⟩)
  rw [image_segment] at h
  exact hA.segment_subset (show f 0 ∈ A by simpa [f]) ht h

/-- A connected part of the third closed set cannot meet both sides
of the cover unless that set meets their overlap. -/
lemma ray_obstruction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S A B C T : Set E} (s : Convex ℝ S)
    (ca : IsClosed A) (cb : IsClosed B) (ct : IsClosed T)
    (a : Convex ℝ A) (b : Convex ℝ B) (c : IsPreconnected (S ∩ C)) (sub : C ⊆ T)
    (cover : S ⊆ (A ∪ B) ∪ T)
    (ab : (S ∩ A ∩ B).Nonempty) (ac : (S ∩ A ∩ C).Nonempty)
    (bc : (S ∩ B ∩ C).Nonempty) : (S ∩ A ∩ B ∩ T).Nonempty := by
  obtain ⟨x, ⟨xs, xa⟩, xb⟩ := ab
  obtain ⟨p, ⟨ps, pa⟩, pc⟩ := ac
  obtain ⟨q, ⟨qs, qb⟩, qc⟩ := bc
  let R (V : Set E) := {y | ∃ z ∈ segment ℝ x y, z ∈ V ∩ T}
  have split : S ∩ C ⊆ R A ∪ R B := by
    intro y hy
    obtain ⟨z, hz, hab, ht⟩ := isPreconnected_closed_iff.mp
      (convex_segment (𝕜 := ℝ) x y).isPreconnected _ _ (ca.union cb) ct
      ((s.segment_subset xs hy.1).trans cover)
      ⟨x, left_mem_segment ℝ x y, Or.inl xa⟩ ⟨y, right_mem_segment ℝ x y, sub hy.2⟩
    rcases hab with ha | hb
    · exact Or.inl ⟨z, hz, ha, ht⟩
    · exact Or.inr ⟨z, hz, hb, ht⟩
  obtain ⟨y, hy, ⟨u, hu, ua, ut⟩, ⟨v, hv, vb, vt⟩⟩ :=
    isPreconnected_closed_iff.mp c (R A) (R B)
      (ray_closed x (ca.inter ct)) (ray_closed x (cb.inter ct)) split
      ⟨p, ⟨ps, pc⟩, p, right_mem_segment ℝ x p, pa, sub pc⟩
      ⟨q, ⟨qs, qc⟩, q, right_mem_segment ℝ x q, qb, sub qc⟩
  rw [segment_eq_image_lineMap] at hu hv
  obtain ⟨i, hi, rfl⟩ := hu
  obtain ⟨j, hj, rfl⟩ := hv
  rcases le_total i j with h | h
  · exact ⟨_, ⟨⟨s.lineMap_mem xs hy.1 hi, ua⟩, earlier_hit b xb hi.1 h vb⟩, ut⟩
  · exact ⟨_, ⟨⟨s.lineMap_mem xs hy.1 hj, earlier_hit a xa hj.1 h ua⟩, vb⟩, vt⟩

variable {d : ℕ} {U : Fin 5 → Set (EuclideanSpace ℝ (Fin d))} {F : Family} {C : Code}

/-- Every subset of a maximal word appears simultaneously at some point. -/
lemma present (mx : Maxima C F) (h : Codes C U) {s : Word}
    (hit : ∃ m ∈ F, s ⊆ m) : ∃ z, ∀ i ∈ s, z ∈ U i := by
  obtain ⟨m,hm,sub⟩ := hit
  obtain ⟨z,hz⟩ := (h m).mp (mx.holds hm)
  exact ⟨z,fun i hi => (hz i).mpr (sub hi)⟩

lemma triple (mx : Maxima C F) (h : Codes C U) {a b c : Fin 5}
    (hit : ∃ m ∈ F, a ∈ m ∧ b ∈ m ∧ c ∈ m) :
    (U a ∩ U b ∩ U c).Nonempty := by
  obtain ⟨m,hm,ha,hb,hc⟩ := hit
  obtain ⟨z,hz⟩ := (h m).mp (mx.holds hm)
  exact ⟨z,⟨(hz _).mpr ha,(hz _).mpr hb⟩,(hz _).mpr hc⟩

lemma absent (mx : Maxima C F) (h : Codes C U) {a b c : Fin 5}
    (avoid : ∀ m ∈ F, a ∈ m → b ∈ m → c ∉ m) :
    ∀ z ∈ U a, z ∈ U b → z ∉ U c := by
  intro z za zb zc
  obtain ⟨s,hs⟩ := pattern U z
  obtain ⟨m,hm,le⟩ := mx.upper ((h s).mpr ⟨z,hs⟩)
  exact avoid _ hm (le ((hs _).mp za)) (le ((hs _).mp zb)) (le ((hs _).mp zc))

lemma cover (h : Codes C U) {a b c e j : Fin 5}
    (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = e ∨ i = j)
    (miss : ({a} : Word) ∉ C) : U a ⊆ (U b ∪ U c) ∪ (U e ∪ U j) := by
  intro x hx
  by_contra bad
  apply miss
  refine (h _).mpr ⟨x,fun i => ?_⟩
  rw [Finset.mem_singleton]
  constructor
  · intro hi
    rcases all i with h|h|h|h|h
    · exact h
    all_goals subst i; exact (bad (by simp [hi])).elim
  · rintro rfl
    exact hx

lemma largeMeet (mx : Maxima C F) (he : ∅ ∈ C) (r : RealizableIn C d)
    (nf : Finset.univ ∉ F) (s : Word) (big : 2 ≤ s.card) (proper : s ≠ Finset.univ)
    (homit : ∀ i ∉ s, ∃ m ∈ F, s ⊆ m ∧ i ∉ m) : s ∈ C := by
  have no : (Finset.univ : Word) ∉ C := by
    intro h
    obtain ⟨m,hm,sub⟩ := mx.upper h
    exact nf (Finset.eq_univ_of_forall (fun i => sub (Finset.mem_univ _)) ▸ hm)
  by_contra miss
  have le := fourMore he no r miss proper (by
    intro i hi
    obtain ⟨m,hm,hmi⟩ := homit i hi
    exact ⟨m,(mx _).mp hm,hmi⟩)
  omega

lemma smallMax (mx : Maxima C F) (r : RealizableIn C d)
    (a : Fin 5) (pair : ∃ m ∈ F, a ∈ m ∧ m.card = 2)
    (homit : ∀ i, i ≠ a → ∃ m ∈ F, a ∈ m ∧ i ∉ m) :
    ({a} : Word) ∈ C := by
  by_contra miss
  obtain ⟨m,hm,ha,sz⟩ := pair
  have two := twoMore r miss (Finset.singleton_subset_iff.mpr ha) ((mx m).mp hm)
    (by
      intro i _ hi
      obtain ⟨t,ht,ha',hi'⟩ := homit i (by simpa using hi)
      exact ⟨t,mx.holds ht,Finset.singleton_subset_iff.mpr ha',hi'⟩)
  simp [sz] at two

end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof

variable {C : Code} {F : Family} {d : ℕ}

abbrev hits (F : Family) (a b c : Fin 5) := ∃ m ∈ F, a ∈ m ∧ b ∈ m ∧ c ∈ m
abbrev misses (F : Family) (a b c : Fin 5) := ∀ m ∈ F, a ∈ m → b ∈ m → c ∉ m
abbrev full (a b c e j : Fin 5) := ∀ i, i = a ∨ i = b ∨ i = c ∨ i = e ∨ i = j

lemma separate (mx : Maxima C F) (r : RealizableIn C d)
    (a b c e j : Fin 5) (all : full a b c e j)
    (abc : hits F a b c) (aej : hits F a e j)
    (bad : misses F a b e ∧ misses F a b j ∧ misses F a c e ∧ misses F a c j) :
    ({a} : Word) ∈ C := by
  obtain ⟨U,h,g⟩ := r
  by_contra miss
  obtain ⟨p,⟨pa,pb⟩,_⟩ := triple mx h abc
  obtain ⟨q,⟨qa,qe⟩,_⟩ := triple mx h aej
  obtain ⟨x,xa,hb,he⟩ := isPreconnected_closed_iff.mp (g a).2.isPreconnected
    _ _ ((g b).1.union (g c).1) ((g e).1.union (g j).1)
    (cover h all miss) ⟨p,pa,Or.inl pb⟩ ⟨q,qa,Or.inl qe⟩
  rcases hb with xb|xc <;> rcases he with xe|xj
  · exact absent mx h bad.1 x xa xb xe
  · exact absent mx h bad.2.1 x xa xb xj
  · exact absent mx h bad.2.2.1 x xa xc xe
  · exact absent mx h bad.2.2.2 x xa xc xj

lemma around (mx : Maxima C F) (r : RealizableIn C d)
    (a b c e j : Fin 5) (all : full a b c e j)
    (abc : hits F a b c) (abe : hits F a b e)
    (more : hits F a c e ∨ hits F a e j ∧ hits F a c j)
    (bad : ∀ m ∈ F, a ∈ m → b ∈ m → c ∈ m → e ∉ m ∧ j ∉ m) :
    ({a} : Word) ∈ C := by
  obtain ⟨U,h,g⟩ := r
  by_contra miss
  have slice : ∃ L : Set (EuclideanSpace ℝ (Fin d)), IsPreconnected (U a ∩ L) ∧
      L ⊆ U e ∪ U j ∧ (U a ∩ U b ∩ L).Nonempty ∧ (U a ∩ U c ∩ L).Nonempty := by
    rcases more with hit|⟨join,hit⟩
    · exact ⟨U e,((g a).2.inter (g e).2).isPreconnected,subset_union_left,
        triple mx h abe,triple mx h hit⟩
    obtain ⟨x,⟨xa,xe⟩,xj⟩ := triple mx h join
    refine ⟨U e ∪ U j,?_,Subset.rfl,?_,?_⟩
    · rw [inter_union_distrib_left]
      exact IsPreconnected.union x ⟨xa,xe⟩ ⟨xa,xj⟩ ((g a).2.inter (g e).2).isPreconnected
        ((g a).2.inter (g j).2).isPreconnected
    · obtain ⟨p,hp,pe⟩ := triple mx h abe
      exact ⟨p,hp,Or.inl pe⟩
    · obtain ⟨p,hp,pj⟩ := triple mx h hit
      exact ⟨p,hp,Or.inr pj⟩
  obtain ⟨L,k,sub,hb,hc⟩ := slice
  obtain ⟨x,⟨⟨xa,xb⟩,xc⟩,xt⟩ := ray_obstruction (g a).2 (g b).1 (g c).1
    ((g e).1.union (g j).1) (g b).2 (g c).2 k sub (cover h all miss)
    (triple mx h abc) hb hc
  obtain ⟨s,hs⟩ := pattern U x
  obtain ⟨m,hm,le⟩ := mx.upper ((h s).mpr ⟨x,hs⟩)
  have no := bad m hm (le ((hs _).mp xa)) (le ((hs _).mp xb)) (le ((hs _).mp xc))
  exact xt.elim (fun h => no.1 (le ((hs e).mp h))) (fun h => no.2 (le ((hs j).mp h)))

lemma neighbours (mx : Maxima C F) (he : ∅ ∈ C) (r : RealizableIn C d)
    (a b z p q : Fin 5) (all : full a b z p q)
    (yes : hits F a b b ∧ hits F a z z ∧ hits F b z z)
    (bad : misses F a b z ∧ misses F a p q ∧ misses F a z q ∧
      misses F b q p ∧ misses F b z p) :
    ({a} : Word) ∈ C ∨ ({b} : Word) ∈ C := by
  obtain ⟨U,h,g⟩ := compactModel he r
  by_contra! miss
  have cov (x : Fin 5) (hx : ({x} : Word) ∉ C) (t : Fin 5 → Prop)
      (ht : ∀ i, i = x ∨ t i) (w : EuclideanSpace ℝ (Fin d)) (hw : w ∈ U x) :
      ∃ i, t i ∧ w ∈ U i := by
    by_contra! neg
    apply hx
    refine (h _).mpr ⟨w,fun i => ?_⟩
    rw [Finset.mem_singleton]
    exact ⟨fun hi => (ht i).resolve_right (fun tt => neg _ tt hi), by rintro rfl; exact hw⟩
  obtain ⟨u,hu,_⟩ := triple mx h yes.1
  obtain ⟨v,hv,_⟩ := triple mx h yes.2.1
  obtain ⟨w,hw,_⟩ := triple mx h yes.2.2
  refine adjacent (g a).2 (g a).1 (g b).2 (g b).1.isClosed (g z).2 (g z).1.isClosed
    (g p).1.isClosed (g q).1.isClosed ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩ ?_ ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨i,hi,mem⟩ := cov a miss.1 (fun i => i=b ∨ i=z ∨ i=p ∨ i=q) all y hy
    rcases hi with rfl|rfl|rfl|rfl <;> simp [mem]
  · intro y hy
    obtain ⟨i,hi,mem⟩ := cov b miss.2 (fun i => i=a ∨ i=z ∨ i=p ∨ i=q)
      (fun i => by have := all i; tauto) y hy
    rcases hi with rfl|rfl|rfl|rfl <;> simp [mem]
  · rintro y hy (hp|hz)
    · exact absent mx h bad.2.1 y hy hp
    · exact absent mx h bad.2.2.1 y hy hz
  · rintro y hy (hq|hz)
    · exact absent mx h bad.2.2.2.1 y hy hq
    · exact absent mx h bad.2.2.2.2 y hy hz
  · exact disjoint_left.mpr fun y hy => absent mx h bad.1 y hy.1 hy.2

end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof


def Compulsory (F K : Family) : Prop :=
  ∀ (C : Code), ∅ ∈ C → Maxima C F → ∀ d, RealizableIn C d → (K : Set Word) ⊆ C

def Model (F K : Family) : Prop :=
  ∀ C : Code, ∅ ∈ C → Maxima C F → (K : Set Word) ⊆ C → RealizableIn C 5

lemma standard {F K : Family} (nec : Compulsory F K) (con : Model F K) : Bound F :=
  fun C he _ mx d r => con C he mx (nec C he mx d r)

def F0 : Family := {{0,1,4},{0,2,4},{1,3,4}}
def K0 : Family := {∅,{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need0 : Compulsory F0 K0 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F0 := by decide
  simp only [K0, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F6 : Family := {{0,1,4},{0,2,4},{1,3,4},{1,2}}
def K6 : Family := {∅,{1},{2},{1,2},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need6 : Compulsory F6 K6 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F6 := by decide
  simp only [K6, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    smallMax mx r 1 (by decide) (by decide),
    smallMax mx r 2 (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F7 : Family := {{0,1,4},{0,2,4},{1,3,4},{0,1,2}}
def K7 : Family := {∅,{0},{0,1},{0,2},{0,1,2},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need7 : Compulsory F7 K7 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F7 := by decide
  simp only [K7, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    around mx r 0 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,1} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,2} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F12 : Family := {{0,1,4},{0,2,4},{1,3,4},{2,3}}
def K12 : Family := {∅,{2},{3},{2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need12 : Compulsory F12 K12 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F12 := by decide
  simp only [K12, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    smallMax mx r 2 (by decide) (by decide),
    smallMax mx r 3 (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F13 : Family := {{0,1,4},{0,2,4},{1,3,4},{0,2,3}}
def K13 : Family := {∅,{0,2},{3},{0,2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
def L13 : Family := {∅,{0},{0,2},{3},{0,2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need13 : Compulsory F13 K13 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F13 := by decide
  simp only [K13, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    largeMeet mx he r nf {0,2} (by decide) (by decide) (by decide),
    separate mx r 3 0 2 1 4 (by decide) (by decide) (by decide) (by simp [misses, F13]),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F15 : Family := {{0,1,4},{0,2,4},{1,3,4},{0,1,2,3}}
def K15 : Family := {∅,{0},{1},{0,1},{0,2},{1,3},{0,1,2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
def L15 : Family := {∅,{0},{1},{0,1},{0,2},{0,1,2},{1,3},{0,1,2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need15 : Compulsory F15 K15 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F15 := by decide
  simp only [K15, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    around mx r 0 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    around mx r 1 0 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,1} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,2} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,3} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F6_9 : Family := {{0,1,4},{0,2,4},{1,3,4},{1,2},{0,3}}
def K6_9 : Family := {∅,{0},{1},{2},{1,2},{3},{0,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need6_9 : Compulsory F6_9 K6_9 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F6_9 := by decide
  simp only [K6_9, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    smallMax mx r 0 (by decide) (by decide),
    smallMax mx r 1 (by decide) (by decide),
    smallMax mx r 2 (by decide) (by decide),
    mx.holds (by decide),
    smallMax mx r 3 (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F6_11 : Family := {{0,1,4},{0,2,4},{1,3,4},{1,2},{0,1,3}}
def K6_11 : Family := {∅,{1},{0,1},{2},{1,2},{1,3},{0,1,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need6_11 : Compulsory F6_11 K6_11 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F6_11 := by decide
  simp only [K6_11, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    smallMax mx r 1 (by decide) (by decide),
    largeMeet mx he r nf {0,1} (by decide) (by decide) (by decide),
    smallMax mx r 2 (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {1,3} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F6_12 : Family := {{0,1,4},{0,2,4},{1,3,4},{1,2},{2,3}}
def K6_12 : Family := {∅,{1},{2},{1,2},{3},{2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need6_12 : Compulsory F6_12 K6_12 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F6_12 := by decide
  simp only [K6_12, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    smallMax mx r 1 (by decide) (by decide),
    smallMax mx r 2 (by decide) (by decide),
    mx.holds (by decide),
    smallMax mx r 3 (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F6_13 : Family := {{0,1,4},{0,2,4},{1,3,4},{1,2},{0,2,3}}
def K6_13 : Family := {∅,{1},{2},{0,2},{1,2},{3},{0,2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
def L6_13 : Family := {∅,{0},{1},{2},{0,2},{1,2},{3},{0,2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need6_13 : Compulsory F6_13 K6_13 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F6_13 := by decide
  simp only [K6_13, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    smallMax mx r 1 (by decide) (by decide),
    smallMax mx r 2 (by decide) (by decide),
    largeMeet mx he r nf {0,2} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    separate mx r 3 0 2 1 4 (by decide) (by decide) (by decide) (by simp [misses, F6_13]),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F7_11 : Family := {{0,1,4},{0,2,4},{1,3,4},{0,1,2},{0,1,3}}
def K7_11 : Family := {∅,{0},{1},{0,1},{0,2},{0,1,2},{1,3},{0,1,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need7_11 : Compulsory F7_11 K7_11 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F7_11 := by decide
  simp only [K7_11, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    around mx r 0 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    around mx r 1 0 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,1} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,2} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {1,3} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F7_12 : Family := {{0,1,4},{0,2,4},{1,3,4},{0,1,2},{2,3}}
def K7_12 : Family := {∅,{0},{0,1},{2},{0,2},{0,1,2},{3},{2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need7_12 : Compulsory F7_12 K7_12 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F7_12 := by decide
  simp only [K7_12, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    around mx r 0 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,1} (by decide) (by decide) (by decide),
    smallMax mx r 2 (by decide) (by decide),
    largeMeet mx he r nf {0,2} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    smallMax mx r 3 (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F7_13 : Family := {{0,1,4},{0,2,4},{1,3,4},{0,1,2},{0,2,3}}
def K7_13 : Family := {∅,{0},{0,1},{0,2},{0,1,2},{3},{0,2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need7_13 : Compulsory F7_13 K7_13 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F7_13 := by decide
  simp only [K7_13, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    around mx r 0 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,1} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,2} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    separate mx r 3 0 2 1 4 (by decide) (by decide) (by decide) (by simp [misses, F7_13]),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F7_14 : Family := {{0,1,4},{0,2,4},{1,3,4},{0,1,2},{1,2,3}}
def K7_14 : Family := {∅,{0},{1},{0,1},{0,2},{1,2},{0,1,2},{1,3},{1,2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need7_14 : Compulsory F7_14 K7_14 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F7_14 := by decide
  simp only [K7_14, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    around mx r 0 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    around mx r 1 0 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,1} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,2} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,2} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {1,3} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F13_14 : Family := {{0,1,4},{0,2,4},{1,3,4},{0,2,3},{1,2,3}}
def K13_14 : Family := {∅,{0,2},{1,3},{2,3},{0,2,3},{1,2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
def L13_14 : Family := {∅,{0},{1},{2},{0,2},{1,3},{2,3},{0,2,3},{1,2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need13_14 : Compulsory F13_14 K13_14 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F13_14 := by decide
  simp only [K13_14, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    largeMeet mx he r nf {0,2} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,3} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {2,3} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F6_9_12 : Family := {{0,1,4},{0,2,4},{1,3,4},{1,2},{0,3},{2,3}}
def K6_9_12 : Family := {∅,{0},{1},{2},{1,2},{3},{0,3},{2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need6_9_12 : Compulsory F6_9_12 K6_9_12 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F6_9_12 := by decide
  simp only [K6_9_12, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    smallMax mx r 0 (by decide) (by decide),
    smallMax mx r 1 (by decide) (by decide),
    smallMax mx r 2 (by decide) (by decide),
    mx.holds (by decide),
    smallMax mx r 3 (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F6_11_12 : Family := {{0,1,4},{0,2,4},{1,3,4},{1,2},{0,1,3},{2,3}}
def K6_11_12 : Family := {∅,{1},{0,1},{2},{1,2},{3},{1,3},{0,1,3},{2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need6_11_12 : Compulsory F6_11_12 K6_11_12 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F6_11_12 := by decide
  simp only [K6_11_12, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    smallMax mx r 1 (by decide) (by decide),
    largeMeet mx he r nf {0,1} (by decide) (by decide) (by decide),
    smallMax mx r 2 (by decide) (by decide),
    mx.holds (by decide),
    smallMax mx r 3 (by decide) (by decide),
    largeMeet mx he r nf {1,3} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F6_11_13 : Family := {{0,1,4},{0,2,4},{1,3,4},{1,2},{0,1,3},{0,2,3}}
def K6_11_13 : Family := {∅,{0},{1},{0,1},{2},{0,2},{1,2},{0,3},{1,3},{0,1,3},{0,2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need6_11_13 : Compulsory F6_11_13 K6_11_13 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F6_11_13 := by decide
  simp only [K6_11_13, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    around mx r 0 1 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide),
    smallMax mx r 1 (by decide) (by decide),
    largeMeet mx he r nf {0,1} (by decide) (by decide) (by decide),
    smallMax mx r 2 (by decide) (by decide),
    largeMeet mx he r nf {0,2} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,3} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,3} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F7_11_12 : Family := {{0,1,4},{0,2,4},{1,3,4},{0,1,2},{0,1,3},{2,3}}
def K7_11_12 : Family := {∅,{0},{1},{0,1},{2},{0,2},{0,1,2},{3},{1,3},{0,1,3},{2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need7_11_12 : Compulsory F7_11_12 K7_11_12 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F7_11_12 := by decide
  simp only [K7_11_12, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    around mx r 0 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    around mx r 1 0 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,1} (by decide) (by decide) (by decide),
    smallMax mx r 2 (by decide) (by decide),
    largeMeet mx he r nf {0,2} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    smallMax mx r 3 (by decide) (by decide),
    largeMeet mx he r nf {1,3} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F7_11_13 : Family := {{0,1,4},{0,2,4},{1,3,4},{0,1,2},{0,1,3},{0,2,3}}
def K7_11_13 : Family := {∅,{0},{1},{0,1},{0,2},{0,1,2},{0,3},{1,3},{0,1,3},{0,2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need7_11_13 : Compulsory F7_11_13 K7_11_13 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F7_11_13 := by decide
  simp only [K7_11_13, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    around mx r 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide),
    around mx r 1 0 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,1} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,2} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,3} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,3} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F7_13_14 : Family := {{0,1,4},{0,2,4},{1,3,4},{0,1,2},{0,2,3},{1,2,3}}
def K7_13_14 : Family := {∅,{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{1,3},{2,3},{0,2,3},{1,2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need7_13_14 : Compulsory F7_13_14 K7_13_14 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F7_13_14 := by decide
  simp only [K7_13_14, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    around mx r 0 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    around mx r 1 0 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,1} (by decide) (by decide) (by decide),
    around mx r 2 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,2} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,2} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {1,3} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {2,3} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

def F7_11_13_14 : Family := {{0,1,4},{0,2,4},{1,3,4},{0,1,2},{0,1,3},{0,2,3},{1,2,3}}
def K7_11_13_14 : Family := {∅,{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
lemma need7_11_13_14 : Compulsory F7_11_13_14 K7_11_13_14 := by
  intro C he mx d r
  have nf : Finset.univ ∉ F7_11_13_14 := by decide
  simp only [K7_11_13_14, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨he,
    around mx r 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide),
    around mx r 1 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,1} (by decide) (by decide) (by decide),
    around mx r 2 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,2} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,2} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    around mx r 3 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide),
    largeMeet mx he r nf {0,3} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,3} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {2,3} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    largeMeet mx he r nf {0,4} (by decide) (by decide) (by decide),
    largeMeet mx he r nf {1,4} (by decide) (by decide) (by decide),
    mx.holds (by decide),
    mx.holds (by decide),
    mx.holds (by decide)⟩

end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof


def reflect : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3

def Check (H T : Family) := ∀ G : Family, G ⊆ T →
  (∀ a ∈ H ∪ G, ∀ b ∈ H ∪ G, a ⊆ b → a = b) → Bound (path ∪ (H ∪ G))

lemma branch {H T : Family} {w : Word}
    (no : Check H T) (yes : Check (insert w H) T) : Check H (insert w T) := by
  intro G sub anti
  by_cases hw : w ∈ G
  · have hs : G.erase w ⊆ T := by
      intro x hx
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp (sub mem)).resolve_left ne
    have eq : insert w H ∪ G.erase w = H ∪ G := by
      rw [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hw]
    have h := yes _ hs
    rw [eq] at h
    exact h anti
  · exact no G (fun x hx => (Finset.mem_insert.mp (sub hx)).resolve_left
      (fun e => hw (e ▸ hx))) anti

lemma block {H T : Family} (a b : Word) (ha : a ∈ H) (hb : b ∈ H) (h : a ⊂ b) :
    Check H T := by
  intro G _ anti
  exact (h.ne (anti a (Finset.mem_union_left G ha) b (Finset.mem_union_left G hb) h.1)).elim

lemma leaf {H F : Family} (e : path ∪ H = F) (h : Bound F) : Check H ∅ := by
  intro G sub _
  have hg : G = ∅ := Finset.Subset.antisymm sub (Finset.empty_subset _)
  rwa [hg,Finset.union_empty,e]

set_option maxHeartbeats 4000000 in
lemma combine
    (b0 : Bound F0)
    (b6 : Bound F6)
    (b7 : Bound F7)
    (b12 : Bound F12)
    (b13 : Bound F13)
    (b15 : Bound F15)
    (b6_9 : Bound F6_9)
    (b6_11 : Bound F6_11)
    (b6_12 : Bound F6_12)
    (b6_13 : Bound F6_13)
    (b7_11 : Bound F7_11)
    (b7_12 : Bound F7_12)
    (b7_13 : Bound F7_13)
    (b7_14 : Bound F7_14)
    (b13_14 : Bound F13_14)
    (b6_9_12 : Bound F6_9_12)
    (b6_11_12 : Bound F6_11_12)
    (b6_11_13 : Bound F6_11_13)
    (b7_11_12 : Bound F7_11_12)
    (b7_11_13 : Bound F7_11_13)
    (b7_13_14 : Bound F7_13_14)
    (b7_11_13_14 : Bound F7_11_13_14)
    : OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H2_R1.H2 := by
  apply path_reduction
  suffices h : Check ∅ others by simpa [Check] using h
  rw [show others = insert ({0,1,2,3} : Word) (insert ({0,1,2} : Word) (insert ({0,1,3} : Word) (insert ({0,2,3} : Word) (insert ({1,2,3} : Word) (insert ({1,2} : Word) (insert ({0,3} : Word) (insert ({2,3} : Word) ((∅ : Family))))))))) by decide]
  apply branch
  · apply branch
    · apply branch
      · apply branch
        · apply branch
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (by decide) b0
                · exact leaf (by decide) b12
              · apply branch
                · exact leaf (F := F6.image (fun s => s.image reflect)) (by decide) (moveBound reflect (by decide) rfl b6)
                · exact leaf (F := F6_12.image (fun s => s.image reflect)) (by decide) (moveBound reflect (by decide) rfl b6_12)
            · apply branch
              · apply branch
                · exact leaf (by decide) b6
                · exact leaf (by decide) b6_12
              · apply branch
                · exact leaf (by decide) b6_9
                · exact leaf (by decide) b6_9_12
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (F := F13.image (fun s => s.image reflect)) (by decide) (moveBound reflect (by decide) rfl b13)
                · exact block {2,3} {1,2,3} (by decide) (by decide) (by decide)
              · apply branch
                · exact leaf (F := F6_13.image (fun s => s.image reflect)) (by decide) (moveBound reflect (by decide) rfl b6_13)
                · exact block {2,3} {1,2,3} (by decide) (by decide) (by decide)
            · exact block {1,2} {1,2,3} (by decide) (by decide) (by decide)
        · apply branch
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (by decide) b13
                · exact block {2,3} {0,2,3} (by decide) (by decide) (by decide)
              · exact block {0,3} {0,2,3} (by decide) (by decide) (by decide)
            · apply branch
              · apply branch
                · exact leaf (by decide) b6_13
                · exact block {2,3} {0,2,3} (by decide) (by decide) (by decide)
              · exact block {0,3} {0,2,3} (by decide) (by decide) (by decide)
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (by decide) b13_14
                · exact block {2,3} {0,2,3} (by decide) (by decide) (by decide)
              · exact block {0,3} {0,2,3} (by decide) (by decide) (by decide)
            · exact block {1,2} {1,2,3} (by decide) (by decide) (by decide)
      · apply branch
        · apply branch
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (F := F7.image (fun s => s.image reflect)) (by decide) (moveBound reflect (by decide) rfl b7)
                · exact leaf (F := F7_12.image (fun s => s.image reflect)) (by decide) (moveBound reflect (by decide) rfl b7_12)
              · exact block {0,3} {0,1,3} (by decide) (by decide) (by decide)
            · apply branch
              · apply branch
                · exact leaf (by decide) b6_11
                · exact leaf (by decide) b6_11_12
              · exact block {0,3} {0,1,3} (by decide) (by decide) (by decide)
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (F := F7_13.image (fun s => s.image reflect)) (by decide) (moveBound reflect (by decide) rfl b7_13)
                · exact block {2,3} {1,2,3} (by decide) (by decide) (by decide)
              · exact block {0,3} {0,1,3} (by decide) (by decide) (by decide)
            · exact block {1,2} {1,2,3} (by decide) (by decide) (by decide)
        · apply branch
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (F := F7_14.image (fun s => s.image reflect)) (by decide) (moveBound reflect (by decide) rfl b7_14)
                · exact block {2,3} {0,2,3} (by decide) (by decide) (by decide)
              · exact block {0,3} {0,1,3} (by decide) (by decide) (by decide)
            · apply branch
              · apply branch
                · exact leaf (by decide) b6_11_13
                · exact block {2,3} {0,2,3} (by decide) (by decide) (by decide)
              · exact block {0,3} {0,1,3} (by decide) (by decide) (by decide)
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (F := F7_13_14.image (fun s => s.image reflect)) (by decide) (moveBound reflect (by decide) rfl b7_13_14)
                · exact block {2,3} {0,2,3} (by decide) (by decide) (by decide)
              · exact block {0,3} {0,1,3} (by decide) (by decide) (by decide)
            · exact block {1,2} {1,2,3} (by decide) (by decide) (by decide)
    · apply branch
      · apply branch
        · apply branch
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (by decide) b7
                · exact leaf (by decide) b7_12
              · apply branch
                · exact leaf (F := F6_11.image (fun s => s.image reflect)) (by decide) (moveBound reflect (by decide) rfl b6_11)
                · exact leaf (F := F6_11_12.image (fun s => s.image reflect)) (by decide) (moveBound reflect (by decide) rfl b6_11_12)
            · exact block {1,2} {0,1,2} (by decide) (by decide) (by decide)
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (by decide) b7_14
                · exact block {2,3} {1,2,3} (by decide) (by decide) (by decide)
              · apply branch
                · exact leaf (F := F6_11_13.image (fun s => s.image reflect)) (by decide) (moveBound reflect (by decide) rfl b6_11_13)
                · exact block {2,3} {1,2,3} (by decide) (by decide) (by decide)
            · exact block {1,2} {0,1,2} (by decide) (by decide) (by decide)
        · apply branch
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (by decide) b7_13
                · exact block {2,3} {0,2,3} (by decide) (by decide) (by decide)
              · exact block {0,3} {0,2,3} (by decide) (by decide) (by decide)
            · exact block {1,2} {0,1,2} (by decide) (by decide) (by decide)
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (by decide) b7_13_14
                · exact block {2,3} {0,2,3} (by decide) (by decide) (by decide)
              · exact block {0,3} {0,2,3} (by decide) (by decide) (by decide)
            · exact block {1,2} {0,1,2} (by decide) (by decide) (by decide)
      · apply branch
        · apply branch
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (by decide) b7_11
                · exact leaf (by decide) b7_11_12
              · exact block {0,3} {0,1,3} (by decide) (by decide) (by decide)
            · exact block {1,2} {0,1,2} (by decide) (by decide) (by decide)
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (F := F7_11_13.image (fun s => s.image reflect)) (by decide) (moveBound reflect (by decide) rfl b7_11_13)
                · exact block {2,3} {1,2,3} (by decide) (by decide) (by decide)
              · exact block {0,3} {0,1,3} (by decide) (by decide) (by decide)
            · exact block {1,2} {0,1,2} (by decide) (by decide) (by decide)
        · apply branch
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (by decide) b7_11_13
                · exact block {2,3} {0,2,3} (by decide) (by decide) (by decide)
              · exact block {0,3} {0,1,3} (by decide) (by decide) (by decide)
            · exact block {1,2} {0,1,2} (by decide) (by decide) (by decide)
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (by decide) b7_11_13_14
                · exact block {2,3} {0,2,3} (by decide) (by decide) (by decide)
              · exact block {0,3} {0,1,3} (by decide) (by decide) (by decide)
            · exact block {1,2} {0,1,2} (by decide) (by decide) (by decide)
  · apply branch
    · apply branch
      · apply branch
        · apply branch
          · apply branch
            · apply branch
              · apply branch
                · exact leaf (by decide) b15
                · exact block {2,3} {0,1,2,3} (by decide) (by decide) (by decide)
              · exact block {0,3} {0,1,2,3} (by decide) (by decide) (by decide)
            · exact block {1,2} {0,1,2,3} (by decide) (by decide) (by decide)
          · exact block {1,2,3} {0,1,2,3} (by decide) (by decide) (by decide)
        · exact block {0,2,3} {0,1,2,3} (by decide) (by decide) (by decide)
      · exact block {0,1,3} {0,1,2,3} (by decide) (by decide) (by decide)
    · exact block {0,1,2} {0,1,2,3} (by decide) (by decide) (by decide)
end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof

abbrev Space := EuclideanSpace ℝ (Fin 5)
abbrev Vec (m : ℕ) := Fin m → ℝ

structure Cut (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  field : Set E
  inside : Set E
  closed : IsClosed field
  conv : Convex ℝ field
  op : IsOpen inside
  cv : Convex ℝ inside
  sub : inside ⊆ field

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def wall [FiniteDimensional ℝ E] (l : E →ₗ[ℝ] ℝ) (b : ℝ) : Cut E where
  field := {x | l x ≤ b}
  inside := {x | l x < b}
  closed := isClosed_le l.continuous_of_finiteDimensional continuous_const
  conv := convex_halfSpace_le l.isLinear b
  op := isOpen_lt l.continuous_of_finiteDimensional continuous_const
  cv := convex_halfSpace_lt l.isLinear b
  sub := fun x h => show l x ≤ b from (show l x < b from h).le

def both (A B : Cut E) : Cut E where
  field := A.field ∩ B.field
  inside := A.inside ∩ B.inside
  closed := A.closed.inter B.closed
  conv := A.conv.inter B.conv
  op := A.op.inter B.op
  cv := A.cv.inter B.cv
  sub := inter_subset_inter A.sub B.sub

def proj {m : ℕ} (i : Fin m) : Vec m →ₗ[ℝ] ℝ := LinearMap.proj i

lemma useChart {F K : Family} (V : Fin 5 → Cut E) (D : Set E)
    (op : IsOpen D) (cv : Convex ℝ D) (L : Space →ᵃ[ℝ] E)
    (starts : ∀ t ∈ F, ∃ v, ‖v‖ = 1 ∧ L v ∈ D ∧ ∀ i ∈ t, L v ∈ (V i).inside)
    (legal : ∀ x ∈ D, ∀ t : Word, (∀ i, x ∈ (V i).field ↔ i ∈ t) → t ∈ K) :
    Model F K := by
  intro C he mx req
  let W (s : C) := L ⁻¹' (D ∩ ⋂ i, ⋂ (_ : i ∈ s.val), (V i).inside)
  have con := L.continuous_of_finiteDimensional
  have wo (s : C) : IsOpen (W s) := (op.inter (isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun _ => (V i).op)).preimage con
  have init (s : C) : ∃ v, ‖v‖ = 1 ∧ v ∈ W s := by
    obtain ⟨t,ht,st⟩ := mx.upper s.property
    obtain ⟨v,hv,hD,hi⟩ := starts t ht
    exact ⟨v,hv,hD,mem_iInter₂.mpr fun i h => hi i (st h)⟩
  obtain ⟨q,inj,hq⟩ := selectDistinct (fun s : C => fun v => ‖v‖ = 1 ∧ v ∈ W s)
    (fun s T ht => by
      obtain ⟨v,hv,hw⟩ := init s
      exact freshPoint (by decide) (wo s) v hv hw T ht)
  refine patches he q inj (fun s => (hq s).1) W wo (fun s => (hq s).2)
    (fun i => L ⁻¹' (V i).field) (fun i => ⟨(V i).closed.preimage con,
      (V i).conv.affine_preimage L⟩) ?_ ?_
  · intro s z hz i hi
    exact (V i).sub (mem_iInter₂.mp hz.2 i hi)
  · intro z hz t ht
    have incl : range q ⊆ L ⁻¹' D := by
      rintro _ ⟨s,rfl⟩
      exact (hq s).2.1
    exact req (legal (L z) (convexHull_min incl (cv.affine_preimage L) hz) t ht)

lemma simpleChart {F K : Family} (V : Fin 5 → Cut E) (D : Set E)
    (op : IsOpen D) (cv : Convex ℝ D) (size : F.card ≤ 6)
    (starts : ∀ t ∈ F, ∃ x ∈ D, ∀ i ∈ t, x ∈ (V i).inside)
    (legal : ∀ x ∈ D, ∀ t : Word, (∀ i, x ∈ (V i).field ↔ i ∈ t) → t ∈ K) :
    Model F K := by
  choose p hp hq using fun t : ↥F => starts t.val t.property
  obtain ⟨L,hL⟩ := interpolate (r := 5) (by decide) (by simpa using size) p
  apply useChart V D op cv L _ legal
  intro t ht
  obtain ⟨v,hv,h⟩ := hL ⟨t,ht⟩
  exact ⟨v,hv,h.symm ▸ hp ⟨t,ht⟩,by rw [h]; exact hq ⟨t,ht⟩⟩

lemma word_eq (s t : Word) : s = t ↔
    (0 ∈ s ↔ 0 ∈ t) ∧ (1 ∈ s ↔ 1 ∈ t) ∧ (2 ∈ s ↔ 2 ∈ t) ∧
    (3 ∈ s ↔ 3 ∈ t) ∧ (4 ∈ s ↔ 4 ∈ t) := by
  constructor
  · rintro rfl; simp
  · rintro ⟨a,b,c,d,e⟩
    ext i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e

end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof


lemma reversed {F L : Family} (inv : ∀ t : Word, t.image reflect ∈ F ↔ t ∈ F)
    (model : Model F L) (C : Code) (he : ∅ ∈ C) (mx : Maxima C F)
    (req : ∀ t ∈ L, t.image reflect ∈ C) : RealizableIn C 5 := by
  apply (perm_real reflect _ _).mpr
  apply model _ (by change (∅ : Word).image reflect ∈ C; simpa)
  · intro s
    rw [perm_max,←mx,inv]
  · exact fun s hs => req s hs

lemma adj13 (model : Model F13 L13) : Bound F13 := by
  intro C he miss mx d r
  have need := need13 _ he mx d r
  have ha := (neighbours mx he r 0 4 3 2 1 (by decide) (by decide) (by simp [misses,F13])).resolve_right miss
  · have inc : L13 ⊆ K13 ∪ ({{0}} : Family) := by decide
    refine model C he mx (fun s hs => ?_)
    rcases Finset.mem_union.mp (inc hs) with h|h
    · exact need h
    · simp only [Finset.mem_singleton] at h
      rcases h with rfl; assumption

lemma adj6_13 (model : Model F6_13 L6_13) : Bound F6_13 := by
  intro C he miss mx d r
  have need := need6_13 _ he mx d r
  have ha := (neighbours mx he r 0 4 3 2 1 (by decide) (by decide) (by simp [misses,F6_13])).resolve_right miss
  · have inc : L6_13 ⊆ K6_13 ∪ ({{0}} : Family) := by decide
    refine model C he mx (fun s hs => ?_)
    rcases Finset.mem_union.mp (inc hs) with h|h
    · exact need h
    · simp only [Finset.mem_singleton] at h
      rcases h with rfl; assumption

lemma adj13_14 (model : Model F13_14 L13_14) : Bound F13_14 := by
  intro C he miss mx d r
  have need := need13_14 _ he mx d r
  have ha := (neighbours mx he r 0 4 3 2 1 (by decide) (by decide) (by simp [misses,F13_14])).resolve_right miss
  have hb := (neighbours mx he r 1 4 2 3 0 (by decide) (by decide) (by simp [misses,F13_14])).resolve_right miss
  rcases neighbours mx he r 2 3 4 0 1 (by decide) (by decide) (by simp [misses,F13_14]) with hc|hd
  · have inc : L13_14 ⊆ K13_14 ∪ ({{0},{1},{2}} : Family) := by decide
    refine model C he mx (fun s hs => ?_)
    rcases Finset.mem_union.mp (inc hs) with h|h
    · exact need h
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> assumption
  · have inc : ∀ t ∈ L13_14, t.image reflect ∈ K13_14 ∪ ({{0},{1},{3}} : Family) := by decide +kernel
    apply reversed (by decide +kernel) model C he mx
    intro t ht
    rcases Finset.mem_union.mp (inc t ht) with h|h
    · exact need h
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with h|h|h <;> rw [h] <;> assumption

end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof


set_option maxHeartbeats 3000000 in
lemma make0 : Model F0 K0 := by
  let V : Fin 5 → Cut (Vec 3) := ![wall (proj 2 - proj 1) 1,
    wall (proj 1 - proj 2) 1,
    both (wall (proj 0) 1) (wall (proj 2) 1),
    both (wall (proj 0) 1) (wall (proj 1) 1),
    wall 0 1]
  have hv0 : V 0 = wall (proj 2 - proj 1) 1 := rfl
  have hv1 : V 1 = wall (proj 1 - proj 2) 1 := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (wall (proj 2) 1) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (wall (proj 1) 1) := rfl
  have hv4 : V 4 = wall 0 1 := rfl
  let D : Cut (Vec 3) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (wall (0 - proj 0 - proj 1 - proj 2) (-90))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F0,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K0,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make6 : Model F6 K6 := by
  let V : Fin 5 → Cut (Vec 4) := ![both (wall (proj 2 - proj 1) 1) (wall (proj 3) 1),
    wall (proj 1 - proj 2) 1,
    both (wall (proj 0) 1) (wall (proj 2) 1),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    wall (proj 3) 1]
  have hv0 : V 0 = both (wall (proj 2 - proj 1) 1) (wall (proj 3) 1) := rfl
  have hv1 : V 1 = wall (proj 1 - proj 2) 1 := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (wall (proj 2) 1) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = wall (proj 3) 1 := rfl
  let D : Cut (Vec 4) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3) (-90)))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F6,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K6,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make7 : Model F7 K7 := by
  let V : Fin 5 → Cut (Vec 4) := ![wall (proj 2 - proj 1 - proj 3) 1,
    wall (proj 1 - proj 2) 1,
    both (wall (proj 0) 1) (wall (proj 2) 1),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    wall (proj 3 - proj 2) 1]
  have hv0 : V 0 = wall (proj 2 - proj 1 - proj 3) 1 := rfl
  have hv1 : V 1 = wall (proj 1 - proj 2) 1 := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (wall (proj 2) 1) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = wall (proj 3 - proj 2) 1 := rfl
  let D : Cut (Vec 4) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3) (-90)))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F7,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K7,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make12 : Model F12 K12 := by
  let V : Fin 5 → Cut (Vec 4) := ![both (wall (proj 2 - proj 1) 1) (wall (proj 3) 1),
    both (wall (proj 1 - proj 2) 1) (wall (proj 3) 1),
    both (wall (proj 0) 1) (wall (proj 2) 1),
    both (wall (proj 0) 1) (wall (proj 1) 1),
    wall (proj 3) 1]
  have hv0 : V 0 = both (wall (proj 2 - proj 1) 1) (wall (proj 3) 1) := rfl
  have hv1 : V 1 = both (wall (proj 1 - proj 2) 1) (wall (proj 3) 1) := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (wall (proj 2) 1) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (wall (proj 1) 1) := rfl
  have hv4 : V 4 = wall (proj 3) 1 := rfl
  let D : Cut (Vec 4) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3) (-90)))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F12,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K12,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make13 : Model F13 L13 := by
  let V : Fin 5 → Cut (Vec 4) := ![wall (proj 2 - proj 1) 1,
    both (wall (proj 1 - proj 2) 1) (wall (proj 3) 1),
    both (wall (proj 0) 1) (both (wall (proj 2) 3) (wall (proj 2 - proj 1) 1)),
    both (wall (proj 0) 1) (wall (proj 1) 1),
    wall (proj 3) 1]
  have hv0 : V 0 = wall (proj 2 - proj 1) 1 := rfl
  have hv1 : V 1 = both (wall (proj 1 - proj 2) 1) (wall (proj 3) 1) := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (both (wall (proj 2) 3) (wall (proj 2 - proj 1) 1)) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (wall (proj 1) 1) := rfl
  have hv4 : V 4 = wall (proj 3) 1 := rfl
  let D : Cut (Vec 4) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3) (-90)))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F13,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [L13,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make15 : Model F15 L15 := by
  let V : Fin 5 → Cut (Vec 4) := ![wall (proj 2 - proj 1) 1,
    wall (proj 1 - proj 2) 1,
    both (wall (proj 0) 1) (both (wall (proj 2) 2) (wall (proj 2 - proj 1) 1)),
    both (wall (proj 0) 1) (wall (proj 1) 1),
    wall (proj 3) 1]
  have hv0 : V 0 = wall (proj 2 - proj 1) 1 := rfl
  have hv1 : V 1 = wall (proj 1 - proj 2) 1 := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (both (wall (proj 2) 2) (wall (proj 2 - proj 1) 1)) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (wall (proj 1) 1) := rfl
  have hv4 : V 4 = wall (proj 3) 1 := rfl
  let D : Cut (Vec 4) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3) (-90)))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F15,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [L15,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make6_9 : Model F6_9 K6_9 := by
  let V : Fin 5 → Cut (Vec 5) := ![both (wall (proj 2 - proj 1) 1) (wall (proj 3) 1),
    both (wall (proj 1 - proj 2) 1) (wall (proj 4) 1),
    both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    both (wall (proj 3) 1) (wall (proj 4) 1)]
  have hv0 : V 0 = both (wall (proj 2 - proj 1) 1) (wall (proj 3) 1) := rfl
  have hv1 : V 1 = both (wall (proj 1 - proj 2) 1) (wall (proj 4) 1) := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = both (wall (proj 3) 1) (wall (proj 4) 1) := rfl
  let D : Cut (Vec 5) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (both (wall (0 - proj 4) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3 - proj 4) (-90))))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F6_9,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 4 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K6_9,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make6_11 : Model F6_11 K6_11 := by
  let V : Fin 5 → Cut (Vec 5) := ![both (wall (proj 2 - proj 1) 1) (wall (proj 3) 1),
    wall (proj 1 - proj 2 - proj 4) 1,
    both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    both (wall (proj 3) 1) (wall (proj 4 - proj 1) 1)]
  have hv0 : V 0 = both (wall (proj 2 - proj 1) 1) (wall (proj 3) 1) := rfl
  have hv1 : V 1 = wall (proj 1 - proj 2 - proj 4) 1 := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = both (wall (proj 3) 1) (wall (proj 4 - proj 1) 1) := rfl
  let D : Cut (Vec 5) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (both (wall (0 - proj 4) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3 - proj 4) (-90))))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F6_11,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 4 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K6_11,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make6_12 : Model F6_12 K6_12 := by
  let V : Fin 5 → Cut (Vec 5) := ![both (wall (proj 2 - proj 1) 1) (both (wall (proj 3) 1) (wall (proj 4) 1)),
    both (wall (proj 1 - proj 2) 1) (wall (proj 4) 1),
    both (wall (proj 0) 1) (wall (proj 2) 1),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    both (wall (proj 3) 1) (wall (proj 4) 1)]
  have hv0 : V 0 = both (wall (proj 2 - proj 1) 1) (both (wall (proj 3) 1) (wall (proj 4) 1)) := rfl
  have hv1 : V 1 = both (wall (proj 1 - proj 2) 1) (wall (proj 4) 1) := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (wall (proj 2) 1) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = both (wall (proj 3) 1) (wall (proj 4) 1) := rfl
  let D : Cut (Vec 5) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (both (wall (0 - proj 4) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3 - proj 4) (-90))))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F6_12,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 4 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K6_12,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make6_13 : Model F6_13 L6_13 := by
  let V : Fin 5 → Cut (Vec 5) := ![both (wall (proj 2 - proj 1) 1) (wall (proj 3) 1),
    both (wall (proj 1 - proj 2) 1) (wall (proj 4) 1),
    both (wall (proj 0) 1) (both (wall (proj 2) 3) (wall (proj 2 - proj 1) 1)),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    both (wall (proj 3) 1) (wall (proj 4) 1)]
  have hv0 : V 0 = both (wall (proj 2 - proj 1) 1) (wall (proj 3) 1) := rfl
  have hv1 : V 1 = both (wall (proj 1 - proj 2) 1) (wall (proj 4) 1) := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (both (wall (proj 2) 3) (wall (proj 2 - proj 1) 1)) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = both (wall (proj 3) 1) (wall (proj 4) 1) := rfl
  let D : Cut (Vec 5) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (both (wall (0 - proj 4) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3 - proj 4) (-90))))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F6_13,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 4 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [L6_13,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make7_11 : Model F7_11 K7_11 := by
  let V : Fin 5 → Cut (Vec 5) := ![wall (proj 2 - proj 1) 1,
    wall (proj 1 - proj 2) 1,
    both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    both (wall (proj 3) 1) (wall (proj 4) 1)]
  have hv0 : V 0 = wall (proj 2 - proj 1) 1 := rfl
  have hv1 : V 1 = wall (proj 1 - proj 2) 1 := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = both (wall (proj 3) 1) (wall (proj 4) 1) := rfl
  let D : Cut (Vec 5) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (both (wall (0 - proj 4) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3 - proj 4) (-90))))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F7_11,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 4 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K7_11,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make7_12 : Model F7_12 K7_12 := by
  let V : Fin 5 → Cut (Vec 5) := ![both (wall (proj 2 - proj 1 - proj 3) 1) (wall (proj 4) 1),
    both (wall (proj 1 - proj 2) 1) (wall (proj 4) 1),
    both (wall (proj 0) 1) (wall (proj 2) 1),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    both (wall (proj 3 - proj 2) 1) (wall (proj 4) 1)]
  have hv0 : V 0 = both (wall (proj 2 - proj 1 - proj 3) 1) (wall (proj 4) 1) := rfl
  have hv1 : V 1 = both (wall (proj 1 - proj 2) 1) (wall (proj 4) 1) := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (wall (proj 2) 1) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = both (wall (proj 3 - proj 2) 1) (wall (proj 4) 1) := rfl
  let D : Cut (Vec 5) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (both (wall (0 - proj 4) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3 - proj 4) (-90))))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F7_12,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 4 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K7_12,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make7_13 : Model F7_13 K7_13 := by
  let V : Fin 5 → Cut (Vec 5) := ![wall (proj 2 - proj 1 - proj 3) 1,
    both (wall (proj 1 - proj 2) 1) (wall (proj 4) 1),
    both (wall (proj 0) 1) (both (wall (proj 2) 3) (wall (proj 2 - proj 1 - proj 3) 1)),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    both (wall (proj 3 - proj 2) 1) (wall (proj 4) 1)]
  have hv0 : V 0 = wall (proj 2 - proj 1 - proj 3) 1 := rfl
  have hv1 : V 1 = both (wall (proj 1 - proj 2) 1) (wall (proj 4) 1) := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (both (wall (proj 2) 3) (wall (proj 2 - proj 1 - proj 3) 1)) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = both (wall (proj 3 - proj 2) 1) (wall (proj 4) 1) := rfl
  let D : Cut (Vec 5) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (both (wall (0 - proj 4) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3 - proj 4) (-90))))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F7_13,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 4 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K7_13,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make7_14 : Model F7_14 K7_14 := by
  let V : Fin 5 → Cut (Vec 5) := ![both (wall (proj 2 - proj 1) 1) (wall (proj 4 - proj 1) 1),
    wall (proj 1 - proj 2 - proj 4) 1,
    both (wall (proj 0) 1) (wall (proj 2) 1),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    both (wall (proj 3) 1) (wall (proj 4) 1)]
  have hv0 : V 0 = both (wall (proj 2 - proj 1) 1) (wall (proj 4 - proj 1) 1) := rfl
  have hv1 : V 1 = wall (proj 1 - proj 2 - proj 4) 1 := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (wall (proj 2) 1) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = both (wall (proj 3) 1) (wall (proj 4) 1) := rfl
  let D : Cut (Vec 5) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (both (wall (0 - proj 4) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3 - proj 4) (-90))))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F7_14,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 4 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K7_14,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make13_14 : Model F13_14 L13_14 := by
  let V : Fin 5 → Cut (Vec 5) := ![both (wall (proj 2 - proj 1) 1) (wall (proj 4) 1),
    wall (proj 1 + proj 3 - proj 2) 1,
    both (wall (proj 0) 1) (wall (proj 2 - proj 3) 1),
    both (wall (proj 0) 1) (wall (proj 1) 2),
    both (wall (proj 3) 2) (wall (proj 4) 1)]
  have hv0 : V 0 = both (wall (proj 2 - proj 1) 1) (wall (proj 4) 1) := rfl
  have hv1 : V 1 = wall (proj 1 + proj 3 - proj 2) 1 := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (wall (proj 2 - proj 3) 1) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (wall (proj 1) 2) := rfl
  have hv4 : V 4 = both (wall (proj 3) 2) (wall (proj 4) 1) := rfl
  let D : Cut (Vec 5) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (both (wall (0 - proj 4) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3 - proj 4) (-90))))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F13_14,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 4 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [L13_14,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make6_9_12 : Model F6_9_12 K6_9_12 := by
  let V : Fin 5 → Cut (Vec 6) := ![both (wall (proj 2 - proj 1) 1) (both (wall (proj 3) 1) (wall (proj 5) 1)),
    both (wall (proj 1 - proj 2) 1) (both (wall (proj 4) 1) (wall (proj 5) 1)),
    both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    both (wall (proj 3) 1) (both (wall (proj 4) 1) (wall (proj 5) 1))]
  have hv0 : V 0 = both (wall (proj 2 - proj 1) 1) (both (wall (proj 3) 1) (wall (proj 5) 1)) := rfl
  have hv1 : V 1 = both (wall (proj 1 - proj 2) 1) (both (wall (proj 4) 1) (wall (proj 5) 1)) := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = both (wall (proj 3) 1) (both (wall (proj 4) 1) (wall (proj 5) 1)) := rfl
  let D : Cut (Vec 6) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (both (wall (0 - proj 4) 0) (both (wall (0 - proj 5) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3 - proj 4 - proj 5) (-90)))))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F6_9_12,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 4 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 5 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K6_9_12,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make6_11_12 : Model F6_11_12 K6_11_12 := by
  let V : Fin 5 → Cut (Vec 6) := ![both (wall (proj 2 - proj 1) 1) (both (wall (proj 3) 1) (wall (proj 5) 1)),
    both (wall (proj 1 - proj 2 - proj 4) 1) (wall (proj 5) 1),
    both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    both (wall (proj 3) 1) (both (wall (proj 4 - proj 1) 1) (wall (proj 5) 1))]
  have hv0 : V 0 = both (wall (proj 2 - proj 1) 1) (both (wall (proj 3) 1) (wall (proj 5) 1)) := rfl
  have hv1 : V 1 = both (wall (proj 1 - proj 2 - proj 4) 1) (wall (proj 5) 1) := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = both (wall (proj 3) 1) (both (wall (proj 4 - proj 1) 1) (wall (proj 5) 1)) := rfl
  let D : Cut (Vec 6) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (both (wall (0 - proj 4) 0) (both (wall (0 - proj 5) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3 - proj 4 - proj 5) (-90)))))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F6_11_12,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 4 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 5 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K6_11_12,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make6_11_13 : Model F6_11_13 K6_11_13 := by
  let V : Fin 5 → Cut (Vec 6) := ![both (wall (proj 2 - proj 1 - proj 5) 1) (wall (proj 3) 1),
    both (wall (proj 1 - proj 2) 1) (wall (proj 5 - proj 2) 1),
    both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    both (wall (proj 3) 1) (both (wall (proj 4) 1) (wall (proj 5) 1))]
  have hv0 : V 0 = both (wall (proj 2 - proj 1 - proj 5) 1) (wall (proj 3) 1) := rfl
  have hv1 : V 1 = both (wall (proj 1 - proj 2) 1) (wall (proj 5 - proj 2) 1) := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = both (wall (proj 3) 1) (both (wall (proj 4) 1) (wall (proj 5) 1)) := rfl
  let D : Cut (Vec 6) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (both (wall (0 - proj 4) 0) (both (wall (0 - proj 5) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3 - proj 4 - proj 5) (-90)))))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F6_11_13,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 4 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 5 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K6_11_13,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make7_11_12 : Model F7_11_12 K7_11_12 := by
  let V : Fin 5 → Cut (Vec 6) := ![both (wall (proj 2 - proj 1) 1) (wall (proj 5) 1),
    both (wall (proj 1 - proj 2) 1) (wall (proj 5) 1),
    both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    both (wall (proj 3) 1) (both (wall (proj 4) 1) (wall (proj 5) 1))]
  have hv0 : V 0 = both (wall (proj 2 - proj 1) 1) (wall (proj 5) 1) := rfl
  have hv1 : V 1 = both (wall (proj 1 - proj 2) 1) (wall (proj 5) 1) := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = both (wall (proj 3) 1) (both (wall (proj 4) 1) (wall (proj 5) 1)) := rfl
  let D : Cut (Vec 6) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (both (wall (0 - proj 4) 0) (both (wall (0 - proj 5) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3 - proj 4 - proj 5) (-90)))))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F7_11_12,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 4 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 5 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K7_11_12,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make7_11_13 : Model F7_11_13 K7_11_13 := by
  let V : Fin 5 → Cut (Vec 6) := ![wall (proj 2 - proj 1 - proj 5) 1,
    both (wall (proj 1 - proj 2) 1) (wall (proj 5 - proj 2) 1),
    both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    both (wall (proj 3) 1) (both (wall (proj 4) 1) (wall (proj 5) 1))]
  have hv0 : V 0 = wall (proj 2 - proj 1 - proj 5) 1 := rfl
  have hv1 : V 1 = both (wall (proj 1 - proj 2) 1) (wall (proj 5 - proj 2) 1) := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (both (wall (proj 2) 1) (wall (proj 4) 1)) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = both (wall (proj 3) 1) (both (wall (proj 4) 1) (wall (proj 5) 1)) := rfl
  let D : Cut (Vec 6) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (both (wall (0 - proj 4) 0) (both (wall (0 - proj 5) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3 - proj 4 - proj 5) (-90)))))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F7_11_13,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 4 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 5 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K7_11_13,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

set_option maxHeartbeats 3000000 in
lemma make7_13_14 : Model F7_13_14 K7_13_14 := by
  let V : Fin 5 → Cut (Vec 6) := ![both (wall (proj 2 - proj 1) 1) (wall (proj 5) 1),
    both (wall (proj 1 - proj 2) 1) (wall (proj 4 - proj 2) 1),
    both (wall (proj 0) 1) (wall (proj 2 - proj 4) 1),
    both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)),
    both (wall (proj 3) 1) (both (wall (proj 4) 1) (wall (proj 5) 1))]
  have hv0 : V 0 = both (wall (proj 2 - proj 1) 1) (wall (proj 5) 1) := rfl
  have hv1 : V 1 = both (wall (proj 1 - proj 2) 1) (wall (proj 4 - proj 2) 1) := rfl
  have hv2 : V 2 = both (wall (proj 0) 1) (wall (proj 2 - proj 4) 1) := rfl
  have hv3 : V 3 = both (wall (proj 0) 1) (both (wall (proj 1) 1) (wall (proj 3) 1)) := rfl
  have hv4 : V 4 = both (wall (proj 3) 1) (both (wall (proj 4) 1) (wall (proj 5) 1)) := rfl
  let D : Cut (Vec 6) := both (wall (0 - proj 0) 0) (both (wall (0 - proj 1) 0) (both (wall (0 - proj 2) 0) (both (wall (0 - proj 3) 0) (both (wall (0 - proj 4) 0) (both (wall (0 - proj 5) 0) (wall (0 - proj 0 - proj 1 - proj 2 - proj 3 - proj 4 - proj 5) (-90)))))))
  apply simpleChart V D.inside D.op D.cv (by decide)
  · intro t ht
    simp only [F7_13_14,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨(fun i => if i.val = 0 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 1 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 2 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 3 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 4 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨(fun i => if i.val = 5 then 100 else 1/10),?_,?_⟩
      · norm_num [D,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,both,wall,proj,Fin.val_ofNat,-Fin.val_eq_zero_iff]
  · intro x hd t ht
    simp only [K7_13_14,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,hv0,hv1,hv2,hv3,hv4,both,wall,proj] at hd ⊢
    grind (splits := 80) only

end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof


def point (a b c d i : ℝ) : Vec 5 := ![a,b,c,d,i]
lemma coord0 (a b c d i : ℝ) : point a b c d i 0 = a := rfl
lemma coord1 (a b c d i : ℝ) : point a b c d i 1 = b := rfl
lemma coord2 (a b c d i : ℝ) : point a b c d i 2 = c := rfl
lemma coord3 (a b c d i : ℝ) : point a b c d i 3 = d := rfl
lemma coord4 (a b c d i : ℝ) : point a b c d i 4 = i := rfl

set_option maxHeartbeats 2000000 in
lemma make7_11_13_14 : Model F7_11_13_14 K7_11_13_14 := by
  let V := fun j : Fin 5 => wall (-proj j) 0
  let D : Cut (Vec 5) := both (wall (proj 0 + proj 1 + proj 2 + proj 3) 0)
    (both (wall (proj 4 - proj 0 - proj 1) 0)
    (both (wall (proj 1 + proj 2 + proj 4) 0)
    (both (wall (proj 0 + proj 3 + proj 4) 0) (wall (proj 2 + proj 3 + proj 4) 0))))
  have init : ∀ t ∈ F7_11_13_14, ∃ x ∈ D.inside, ∀ i ∈ t, 0 < x i := by
    intro t ht
    simp only [F7_11_13_14,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨point 1 1 (-10) (-10) 1,?_,?_⟩
      · norm_num [D,both,wall,proj,coord0,coord1,coord2,coord3,coord4]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [coord0,coord1,coord2,coord3,coord4]
    · refine ⟨point 6 (-4) 1 (-10) 1,?_,?_⟩
      · norm_num [D,both,wall,proj,coord0,coord1,coord2,coord3,coord4]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [coord0,coord1,coord2,coord3,coord4]
    · refine ⟨point (-4) 6 (-10) 1 1,?_,?_⟩
      · norm_num [D,both,wall,proj,coord0,coord1,coord2,coord3,coord4]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [coord0,coord1,coord2,coord3,coord4]
    · refine ⟨point 1 1 1 (-10) (-10),?_,?_⟩
      · norm_num [D,both,wall,proj,coord0,coord1,coord2,coord3,coord4]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [coord0,coord1,coord2,coord3,coord4]
    · refine ⟨point 1 1 (-10) 1 (-10),?_,?_⟩
      · norm_num [D,both,wall,proj,coord0,coord1,coord2,coord3,coord4]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [coord0,coord1,coord2,coord3,coord4]
    · refine ⟨point 1 (-10) 1 1 (-10),?_,?_⟩
      · norm_num [D,both,wall,proj,coord0,coord1,coord2,coord3,coord4]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [coord0,coord1,coord2,coord3,coord4]
    · refine ⟨point (-10) 1 1 1 (-10),?_,?_⟩
      · norm_num [D,both,wall,proj,coord0,coord1,coord2,coord3,coord4]
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> norm_num [coord0,coord1,coord2,coord3,coord4]
  let f : Space ≃ₗ[ℝ] Vec 5 := WithLp.linearEquiv 2 ℝ _
  refine useChart V D.inside D.op D.cv f.toAffineEquiv.toAffineMap ?_ ?_
  · intro t ht
    obtain ⟨x,hx,pos⟩ := init t ht
    have hn : x ≠ 0 := by
      rintro rfl
      norm_num [D,both,wall,proj] at hx
    let y := f.symm x
    have yn : y ≠ 0 := (map_ne_zero_iff f.symm f.symm.injective).mpr hn
    let r := ‖y‖⁻¹
    have pr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr yn)
    refine ⟨r • y,?_,?_,?_⟩
    · rw [norm_smul, Real.norm_of_nonneg pr.le]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr yn)
    · change f (r • f.symm x) ∈ D.inside
      rw [map_smul, f.apply_symm_apply]
      have neg (z : ℝ) : r * z < 0 ↔ z < 0 := by
        simpa only [mul_zero] using (mul_lt_mul_iff_right₀ pr : r * z < r * 0 ↔ z < 0)
      simp only [D,both,wall,mem_inter_iff,mem_ofPred_eq,map_smul,smul_eq_mul,neg]
      exact hx
    · intro i hi
      change -(f (r • f.symm x) i) < 0
      rw [map_smul, f.apply_symm_apply,Pi.smul_apply,smul_eq_mul]
      exact neg_neg_of_pos (mul_pos pr (pos i hi))
  · intro x hd t ht
    simp only [K7_11_13_14,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [D,V,both,wall,proj] at hd ⊢
    grind (splits := 80) only

end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400182
-- Credit: @PythonProgrammer77
-- Variant of polytopeCuts with a protected part of the hull. Only
-- selected vertices require supporting functionals, and nearby words
-- may shrink to any allowed intersection with the selected word.
lemma partialCuts {J : Type} [Finite J] (act : J → Prop)
    (q : J → Space) (f : J → Space →L[ℝ] ℝ)
    (sep : ∀ i, act i → ∀ j, i ≠ j → f i (q i) < f i (q j))
    (O : J → Set Space) (op : ∀ i, act i → IsOpen (O i)) (mem : ∀ i, act i → q i ∈ O i) :
    ∃ H : J → Set Space, (∀ i, IsClosed (H i) ∧ Convex ℝ (H i)) ∧
      (∀ i, act i → q i ∉ H i) ∧ (∀ i j, i ≠ j → q j ∈ H i) ∧
      (∀ i, ¬ act i → q i ∈ H i) ∧
      ∀ z ∈ convexHull ℝ (range q), ∀ i, z ∉ H i →
        act i ∧ z ∈ O i ∧ ∀ j, i ≠ j → z ∈ H j := by
  classical
  let K := convexHull ℝ (range q)
  have kc := (finite_range q).isCompact_convexHull ℝ
  obtain ⟨N,hN,dis⟩ := (finite_range q).t2_separation
  have expose (i : J) (ac : act i) : K ⊆ {z | z = q i ∨ f i (q i) < f i z} := by
    apply convexHull_min
    · rintro _ ⟨j,rfl⟩
      by_cases h : i = j
      · exact Or.inl (congrArg q h.symm)
      · exact Or.inr (sep i ac j h)
    · apply convex_iff_forall_pos.mpr
      rintro x hx y hy a b ha hb hab
      change _ = q i ∨ f i (q i) < f i (a • x + b • y)
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      rcases hx with rfl|hx <;> rcases hy with rfl|hy
      · left
        rw [← add_smul,hab,one_smul]
      · right
        nlinarith [mul_lt_mul_of_pos_left hy hb,congrArg (fun t => t * f i (q i)) hab]
      · right
        nlinarith [mul_lt_mul_of_pos_left hx ha,congrArg (fun t => t * f i (q i)) hab]
      · right
        nlinarith [mul_lt_mul_of_pos_left hx ha,mul_lt_mul_of_pos_left hy hb,
          congrArg (fun t => t * f i (q i)) hab]
  have cutoff (i : J) (ac : act i) : ∃ r : ℝ, f i (q i) < r ∧
      ∀ z ∈ K, f i z < r → z ∈ O i ∩ N (q i) := by
    let A := K \ (O i ∩ N (q i))
    rcases A.eq_empty_or_nonempty with ha|ha
    · refine ⟨f i (q i) + 1, by linarith, fun z hz _ => ?_⟩
      by_contra bad
      exact (Set.notMem_empty z) (ha ▸ (show z ∈ A from ⟨hz,bad⟩))
    · have compact : IsCompact A := kc.diff ((op i ac).inter (hN _).2)
      obtain ⟨z,hz,hmin⟩ := compact.exists_isMinOn ha (f i).continuous.continuousOn
      have ne : z ≠ q i := fun e => hz.2 (e.symm ▸ (show q i ∈ O i ∩ N (q i)
        from ⟨mem i ac,(hN _).1⟩))
      refine ⟨f i z, (expose i ac hz.1).resolve_left ne, fun w hw hw' => ?_⟩
      by_contra bad
      exact hw'.not_ge (hmin (show w ∈ A from ⟨hw,bad⟩))
  choose r hr good using cutoff
  let H (i : J) := ⋂ a : act i, {z | r i a ≤ f i z}
  have why (z) (hz : z ∈ K) (i) (hi : z ∉ H i) : act i ∧ z ∈ O i ∩ N (q i) := by
    obtain ⟨a,ha⟩ := not_forall.mp (mt mem_iInter.mpr hi)
    exact ⟨a,good i a z hz (lt_of_not_ge ha)⟩
  have neq (i) (ac : act i) (j) (ne : i ≠ j) : q i ≠ q j :=
    fun e => (sep i ac j ne).ne (congrArg (f i) e)
  have away (i) (ac : act i) (j) (ne : i ≠ j) :=
    dis (mem_range_self i) (mem_range_self j) (neq i ac j ne)
  refine ⟨H,fun i => ⟨isClosed_iInter fun a => isClosed_le continuous_const (f i).continuous,
    convex_iInter fun a => convex_halfSpace_ge (f i).toLinearMap.isLinear _⟩,
    fun i ac h => (hr i ac).not_ge (mem_iInter.mp h ac),?_,
    fun i na => mem_iInter.mpr fun a => (na a).elim,?_⟩
  · intro i j ne
    by_contra bad
    obtain ⟨ac,_,hz⟩ := why _ (subset_convexHull ℝ _ (mem_range_self j)) i bad
    exact disjoint_left.mp (away i ac j ne) hz (hN _).1
  · intro z hz i hi
    obtain ⟨ac,hO,hn⟩ := why z hz i hi
    refine ⟨ac,hO,fun j ne => ?_⟩
    by_contra bad
    exact disjoint_left.mp (away i ac j ne) hn (why z hz j bad).2.2

lemma caps {C : Code} (he : ∅ ∈ C) (V : Fin 5 → Set Space)
    (vc : ∀ i, IsClosed (V i) ∧ Convex ℝ (V i))
    (old : ∀ z, ∀ t : Word, (∀ i, z ∈ V i ↔ i ∈ t) → t ∈ C)
    (act : C → Prop) (q : C → Space) (f : C → Space →L[ℝ] ℝ)
    (sep : ∀ s, act s → ∀ t, s ≠ t → f s (q s) < f s (q t))
    (seen : ∀ s, ∀ i ∈ s.val, q s ∈ V i)
    (exactly : ∀ s, ¬ act s → ∀ i, q s ∈ V i → i ∈ s.val)
    (O : C → Set Space) (op : ∀ s, act s → IsOpen (O s))
    (mem : ∀ s, act s → q s ∈ O s)
    (allowed : ∀ s, act s → ∀ z ∈ O s, ∀ t : Word, (∀ i, z ∈ V i ↔ i ∈ t) →
      t ∩ s.val ∈ C) : RealizableIn C 5 := by
  classical
  obtain ⟨H,hH,out,keep,fixed,locality⟩ := partialCuts act q f sep O op mem
  let K := convexHull ℝ (range q)
  let U (i : Fin 5) := (K ∩ V i) ∩ ⋂ s : C, ⋂ (_ : i ∉ s.val), H s
  have reg (i) : IsClosed (U i) ∧ Convex ℝ (U i) :=
    ⟨(((finite_range q).isCompact_convexHull ℝ).isClosed.inter (vc i).1).inter
        (isClosed_iInter fun s => isClosed_iInter fun _ => (hH s).1),
      ((convex_convexHull ℝ _).inter (vc i).2).inter
        (convex_iInter fun s => convex_iInter fun _ => (hH s).2)⟩
  refine ⟨U,?_,reg⟩
  intro a
  constructor
  · intro ha
    let s : C := ⟨a,ha⟩
    refine ⟨q s,fun i => ?_⟩
    change q s ∈ U i ↔ i ∈ s.val
    constructor
    · intro hin
      by_cases ac : act s
      · by_contra h
        exact out s ac (mem_iInter₂.mp hin.2 s h)
      · exact exactly s ac i hin.1.2
    · intro hi
      refine ⟨⟨subset_convexHull ℝ _ (mem_range_self s),seen s i hi⟩,
        mem_iInter₂.mpr fun t ht => keep t s (fun eq => ht (eq.symm ▸ hi))⟩
  · rintro ⟨z,hz⟩
    by_cases hk : z ∈ K
    · by_cases h : ∀ s, z ∈ H s
      · exact old z a (fun i => ⟨fun hi => (hz i).mp ⟨⟨hk,hi⟩,mem_iInter₂.mpr fun s _ => h s⟩,
          fun hi => ((hz i).mpr hi).1.2⟩)
      obtain ⟨s,hs⟩ := not_forall.mp h
      obtain ⟨ac,ho,rest⟩ := locality z hk s hs
      obtain ⟨t,ht⟩ := pattern V z
      have eq : a = t ∩ s.val := by
        ext i
        rw [← hz,Finset.mem_inter,← ht]
        constructor
        · intro h
          exact ⟨h.1.2,Classical.byContradiction (by
            intro hn
            exact hs (mem_iInter₂.mp h.2 s hn))⟩
        · rintro ⟨hi,hsi⟩
          exact ⟨⟨hk,hi⟩,mem_iInter₂.mpr fun w hw => rest w (fun e => hw (e ▸ hsi))⟩
      rw [eq]
      exact allowed s ac z ho t ht
    · have eq : a = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => hk ((hz i).mpr hi).1.1
      rwa [eq]

end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof

def same (k : ℕ) (x y : Space) := ∀ j : Fin 5, j.val + 1 < k → x j = y j

def fits {J : Type} (k : ℕ) (act : J → Prop) :=
  k ≤ 4 ∨ (k ≤ 5 ∧ ∀ i, act i → ∀ j, act j → ∀ l, act l → i = j ∨ i = l ∨ j = l) ∨
    (∀ i, ¬ act i)

noncomputable def axis (i : Fin 5) : Space →L[ℝ] ℝ := EuclideanSpace.proj i

lemma frame {J : Type} [Finite J] (k : ℕ) (act : J → Prop) (p : J → Space)
    (cap : fits k act) :
    ∃ q : J → Space, ∃ f : J → Space →L[ℝ] ℝ, (∀ s, same k (q s) (p s)) ∧
      ∀ s, act s → ∀ t, s ≠ t → f s (q s) < f s (q t) := by
  classical
  rcases cap with cap|⟨cap,few⟩|none
  · let := Fintype.ofFinite J
    let e := Fintype.equivFin J
    let u (i) : ℝ := (e i).val
    let q (i) : Space := WithLp.toLp 2 (fun j : Fin 5 =>
      if j = 4 then (if act i then u i ^ 2 - 1 else 0)
      else if j = 3 then (if act i then u i else 0) else p i j)
    refine ⟨q, fun i => axis 4 - (2 * u i) • axis 3, ?_, ?_⟩
    · intro i j hj
      have h4 : j ≠ 4 := by omega
      have h3 : j ≠ 3 := by omega
      simp [q,h4,h3]
    · intro s hs t ne
      change q s 4 - 2 * u s * q s 3 < q t 4 - 2 * u s * q t 3
      have diff : u s ≠ u t := fun h => ne (e.injective (Fin.ext (Nat.cast_injective h)))
      by_cases ht : act t
      · norm_num [q,hs,ht,show (3 : Fin 5) ≠ 4 by decide]
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr diff)]
      · norm_num [q,hs,ht,show (3 : Fin 5) ≠ 4 by decide]
        nlinarith [sq_nonneg (u s)]
  · by_cases h : ∃ i, act i
    · obtain ⟨i,hi⟩ := h
      let u (j) : ℝ := if j = i then -1 else if act j then 1 else 0
      let q (s) : Space := WithLp.toLp 2 (fun j : Fin 5 => if j = 4 then u s else p s j)
      refine ⟨q, fun s => if s = i then axis 4 else -axis 4, ?_, ?_⟩
      · intro s j hj
        have h4 : j ≠ 4 := by omega
        simp [q,h4]
      · intro s hs t st
        by_cases si : s = i
        · subst s
          simp only
          change u i < u t
          by_cases ht : act t <;> norm_num [u,Ne.symm st,ht]
        · simp only [if_neg si]
          change -u s < -u t
          by_cases ti : t = i
          · norm_num [u,si,hs,ti]
          have ht : ¬ act t := fun at' =>
            (few s hs t at' i hi).elim st (fun h' => h'.elim si ti)
          norm_num [u,si,hs,ti,ht]
    · exact ⟨p,fun _ => 0,fun _ _ _ => rfl,fun s hs => (h ⟨s,hs⟩).elim⟩
  · exact ⟨p,fun _ => 0,fun _ _ _ => rfl,fun s hs => (none s hs).elim⟩

end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof


def planar : Family := {∅,{0},{1},{0,1},{0,2},{1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{0,4},{1,4},{0,1,4},{0,2,4},{1,3,4}}
def rooms : Family := {{0,1,4},{0,2,4},{1,3,4},{0,2,3},{1,2,3}}

noncomputable def onPlane (a b : ℝ) : Space :=
  WithLp.toLp 2 (fun j : Fin 5 => if j.val = 0 then a else if j.val = 1 then b else 0)

set_option maxHeartbeats 3000000 in
lemma plane {C : Code} (he : ∅ ∈ C) (miss : ({4} : Word) ∉ C)
    (mx : Maxima C F15) (na : ({0,1,2} : Word) ∉ C) (nb : ({0,1,3} : Word) ∉ C)
    (req : (planar : Code) ⊆ C) : RealizableIn C 5 := by
  classical
  let g (i : Fin 5) := (axis i).toLinearMap
  let V : Fin 5 → Cut Space := ![wall ((2 : ℝ) • g 0 - g 1) 0,
    wall ((-2 : ℝ) • g 0 - g 1) 0,
    wall (g 0 + (2 : ℝ) • g 1) 0,
    wall (-g 0 + (2 : ℝ) • g 1) 0,
    wall (-g 1) (-6)]
  have hv0 : V 0 = wall ((2 : ℝ) • g 0 - g 1) 0 := rfl
  have hv1 : V 1 = wall ((-2 : ℝ) • g 0 - g 1) 0 := rfl
  have hv2 : V 2 = wall (g 0 + (2 : ℝ) • g 1) 0 := rfl
  have hv3 : V 3 = wall (-g 0 + (2 : ℝ) • g 1) 0 := rfl
  have hv4 : V 4 = wall (-g 1) (-6) := rfl
  have ga (i) (z : Space) : g i z = z i := rfl
  have nice (z p : Space) (h : same 3 z p) (i : Fin 5) :
      (z ∈ (V i).inside ↔ p ∈ (V i).inside) ∧ (z ∈ (V i).field ↔ p ∈ (V i).field) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,wall,ga,h 0 (by decide),h 1 (by decide)]
  have legal : ∀ z, ∀ t : Word, (∀ i, z ∈ (V i).field ↔ i ∈ t) → t ∈ C := by
    intro z t ht
    apply req
    change t ∈ planar
    simp only [planar,Finset.mem_insert,Finset.mem_singleton,word_eq,←ht]
    clear ht
    norm_num [hv0,hv1,hv2,hv3,hv4,wall,ga]
    grind (splits := 80) only
  have start (t) (ht : t ∈ rooms) : ∃ z, ∀ i ∈ t, z ∈ (V i).inside := by
    simp only [rooms,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · refine ⟨onPlane 0 8, fun i hi => ?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,wall,ga,onPlane,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨onPlane (-20) 8, fun i hi => ?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,wall,ga,onPlane,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨onPlane 20 8, fun i hi => ?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,wall,ga,onPlane,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨onPlane (-4) (-4), fun i hi => ?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,wall,ga,onPlane,Fin.val_ofNat,-Fin.val_eq_zero_iff]
    · refine ⟨onPlane 4 (-4), fun i hi => ?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,wall,ga,onPlane,Fin.val_ofNat,-Fin.val_eq_zero_iff]

  let act (s : C) := s.val ≠ {0,1,2,3}
  have init (s : C) : ∃ p, (act s → ∀ i ∈ s.val, p ∈ (V i).inside) ∧
      (¬ act s → ∀ i, p ∈ (V i).field ↔ i ∈ s.val) := by
    by_cases hs : act s
    · have all : ∀ a : Word, ∀ b ∈ F15, a ⊆ b → a ≠ {4} → a ≠ {0,1,2} →
          a ≠ {0,1,3} → a ≠ {0,1,2,3} → ∃ t ∈ rooms, a ⊆ t := by decide +kernel
      obtain ⟨b,hb,sub⟩ := mx.upper s.property
      obtain ⟨t,ht,st⟩ := all s.val b hb sub (fun e => miss (e ▸ s.property))
        (fun e => na (e ▸ s.property)) (fun e => nb (e ▸ s.property)) hs
      obtain ⟨z,hz⟩ := start t ht
      exact ⟨z,fun _ i hi => hz i (st hi), fun hn => (hn hs).elim⟩
    · refine ⟨0,fun a => (hs a).elim,fun _ i => ?_⟩
      rw [not_ne_iff.mp hs]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> norm_num [hv0,hv1,hv2,hv3,hv4,wall,ga]; decide
  choose p hp heq using init
  obtain ⟨q,f,fixed,sep⟩ := frame 3 act p (Or.inl (by decide))
  let O (s : C) := ⋂ i, ⋂ (_ : i ∈ s.val), (V i).inside
  have mem (s : C) (hs : act s) (i) (hi : i ∈ s.val) :=
    (nice _ _ (fixed s) i).1.mpr (hp s hs i hi)
  refine caps he (fun i => (V i).field) (fun i => ⟨(V i).closed,(V i).conv⟩) legal
    act q f sep ?_ ?_ O (fun _ _ => isOpen_iInter_of_finite fun i =>
      isOpen_iInter_of_finite fun _ => (V i).op) (fun s hs => mem_iInter₂.mpr (mem s hs)) ?_
  · intro s i hi
    by_cases ac : act s
    · exact (V i).sub (mem s ac i hi)
    · exact (nice _ _ (fixed s) i).2.mpr ((heq s ac i).mpr hi)
  · exact fun s h i hi => (heq s h i).mp ((nice _ _ (fixed s) i).2.mp hi)
  · intro s _ z hz t ht
    have sub : s.val ⊆ t := fun i hi => (ht i).mp ((V i).sub (mem_iInter₂.mp hz i hi))
    rw [Finset.inter_eq_right.mpr sub]
    exact s.property
end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof


def face : Family := {∅,{0},{1},{0,1},{2},{0,2},{1,2},{3},{0,3},{1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{3,4},{1,3,4}}

def meets (s P : Word) := ∃ i ∈ P, i ∈ s

lemma bridge {B : Code} {d : ℕ} (r : RealizableIn B d)
    (a b w L P Q : Word) (G : Family)
    (left : a ∈ B) (right : b ∈ B) (valid : ∀ s ∈ B, s ∈ G)
    (hl : L ⊆ a ∧ meets a P) (hr : L ⊆ b ∧ meets b Q)
    (test : ∀ s ∈ G, L ⊆ s → s ≠ w →
      (meets s P ∨ meets s Q) ∧ ¬ (meets s P ∧ meets s Q)) : w ∈ B := by
  obtain ⟨U,h,g⟩ := r
  obtain ⟨x,hx⟩ := (h a).mp left
  obtain ⟨y,hy⟩ := (h b).mp right
  let S := ⋂ i, ⋂ (_ : i ∈ L), U i
  let V (R : Word) := ⋃ i ∈ R, U i
  have conn : Convex ℝ S := convex_iInter fun i => convex_iInter fun _ => (g i).2
  have cls (R) : IsClosed (V R) := isClosed_biUnion_finset fun i _ => (g i).1
  have mem (z) (s : Word) (hz : ∀ i, z ∈ U i ↔ i ∈ s) (R) :
      z ∈ V R ↔ meets s R := by simp only [V,mem_iUnion₂,hz,meets,exists_prop]
  have ne₁ : (S ∩ V P).Nonempty := ⟨x,mem_iInter₂.mpr (fun i hi =>
    (hx i).mpr (hl.1 hi)),(mem x a hx P).mpr hl.2⟩
  have ne₂ : (S ∩ V Q).Nonempty := ⟨y,mem_iInter₂.mpr (fun i hi =>
    (hy i).mpr (hr.1 hi)),(mem y b hy Q).mpr hr.2⟩
  by_contra miss
  have bothSides (z) (hz : z ∈ S) : z ∈ V P ∪ V Q ∧ ¬ (z ∈ V P ∧ z ∈ V Q) := by
    obtain ⟨s,hs⟩ := pattern U z
    have bs := (h s).mpr ⟨z,hs⟩
    rw [mem_union,mem z s hs,mem z s hs]
    exact test s (valid s bs) (fun i hi => (hs i).mp (mem_iInter₂.mp hz i hi))
      (fun e => miss (e ▸ bs))
  obtain ⟨z,hz,hp,hq⟩ := isPreconnected_closed_iff.mp conn.isPreconnected _ _
    (cls P) (cls Q) (fun z hz => (bothSides z hz).1) ne₁ ne₂
  exact (bothSides z hz).2 ⟨hp,hq⟩

variable {B : Code} {d : ℕ}

lemma plusI (r : RealizableIn B d) (val : ∀ s ∈ B, s ∈ face)
    (a b : Word) (ha : a ∈ B) (hb : b ∈ B) (ca : {2,4} ⊆ a) (db : {3,4} ⊆ b) :
    ({0,2,4} : Word) ∈ B ∧ ({1,3,4} : Word) ∈ B ∧ ({0,1,4} : Word) ∈ B := by
  have lc : {4} ⊆ a := Finset.Subset.trans (by decide) ca
  have rd : {4} ⊆ b := Finset.Subset.trans (by decide) db
  have c := ca (show (2 : Fin 5) ∈ ({2,4} : Word) by decide)
  have d' := db (show (3 : Fin 5) ∈ ({3,4} : Word) by decide)
  refine ⟨?_,?_,?_⟩
  · exact bridge r a b {0,2,4} {4} {2} {0,1,3} face ha hb val
      ⟨lc,2,by decide,c⟩ ⟨rd,3,by decide,d'⟩ (by unfold meets; decide +kernel)
  · exact bridge r a b {1,3,4} {4} {0,1,2} {3} face ha hb val
      ⟨lc,2,by decide,c⟩ ⟨rd,3,by decide,d'⟩ (by unfold meets; decide +kernel)
  · exact bridge r a b {0,1,4} {4} {0,2} {1,3} face ha hb val
      ⟨lc,2,by decide,c⟩ ⟨rd,3,by decide,d'⟩ (by unfold meets; decide +kernel)

def gap (C : Code) := ({2,3} : Word) ∉ C ∨ ({0,2,3} : Word) ∉ C ∨ ({1,2,3} : Word) ∉ C

lemma from6 (r : RealizableIn B d) (val : ∀ s ∈ B, s ∈ face)
    (g : gap B) (m : ({2} : Word) ∉ B)
    (ha : ({1,2} : Word) ∈ B) (hb : ({0,2,4} : Word) ∈ B) : ({0,1,2,3} : Word) ∈ B := by
  rcases g with h|h|h
  ·
    exact bridge r {1,2} {0,2,4} {0,1,2,3} {2} {1} {0,4}
      (face \ {{2},{2,3}}) ha hb
      (fun s h => Finset.mem_sdiff.mpr ⟨val s h,by
        simp only [Finset.mem_insert,Finset.mem_singleton]
        grind⟩)
      (by unfold meets; decide) (by unfold meets; decide) (by unfold meets; decide +kernel)
  ·
    exact bridge r {1,2} {0,2,4} {0,1,2,3} {2} {1,3} {0,4}
      (face \ {{2},{0,2,3}}) ha hb
      (fun s h => Finset.mem_sdiff.mpr ⟨val s h,by
        simp only [Finset.mem_insert,Finset.mem_singleton]
        grind⟩)
      (by unfold meets; decide) (by unfold meets; decide) (by unfold meets; decide +kernel)
  ·
    exact bridge r {1,2} {0,2,4} {0,1,2,3} {2} {1} {0,3,4}
      (face \ {{2},{1,2,3}}) ha hb
      (fun s h => Finset.mem_sdiff.mpr ⟨val s h,by
        simp only [Finset.mem_insert,Finset.mem_singleton]
        grind⟩)
      (by unfold meets; decide) (by unfold meets; decide) (by unfold meets; decide +kernel)
lemma from9 (r : RealizableIn B d) (val : ∀ s ∈ B, s ∈ face)
    (g : gap B) (m : ({3} : Word) ∉ B)
    (ha : ({0,3} : Word) ∈ B) (hb : ({1,3,4} : Word) ∈ B) : ({0,1,2,3} : Word) ∈ B := by
  rcases g with h|h|h
  ·
    exact bridge r {0,3} {1,3,4} {0,1,2,3} {3} {0} {1,4}
      (face \ {{3},{2,3}}) ha hb
      (fun s h => Finset.mem_sdiff.mpr ⟨val s h,by
        simp only [Finset.mem_insert,Finset.mem_singleton]
        grind⟩)
      (by unfold meets; decide) (by unfold meets; decide) (by unfold meets; decide +kernel)
  ·
    exact bridge r {0,3} {1,3,4} {0,1,2,3} {3} {0} {1,2,4}
      (face \ {{3},{0,2,3}}) ha hb
      (fun s h => Finset.mem_sdiff.mpr ⟨val s h,by
        simp only [Finset.mem_insert,Finset.mem_singleton]
        grind⟩)
      (by unfold meets; decide) (by unfold meets; decide) (by unfold meets; decide +kernel)
  ·
    exact bridge r {0,3} {1,3,4} {0,1,2,3} {3} {0,2} {1,4}
      (face \ {{3},{1,2,3}}) ha hb
      (fun s h => Finset.mem_sdiff.mpr ⟨val s h,by
        simp only [Finset.mem_insert,Finset.mem_singleton]
        grind⟩)
      (by unfold meets; decide) (by unfold meets; decide) (by unfold meets; decide +kernel)
lemma fromPair (r : RealizableIn B d) (val : ∀ s ∈ B, s ∈ face)
    (m : ({2,3} : Word) ∉ B) (ha : ({0,2,3} : Word) ∈ B) (hb : ({1,2,3} : Word) ∈ B) :
    ({0,1,2,3} : Word) ∈ B := by
  ·
    exact bridge r {0,2,3} {1,2,3} {0,1,2,3} {2,3} {0} {1}
      (face \ {{2,3}}) ha hb
      (fun s h => Finset.mem_sdiff.mpr ⟨val s h,by
        simp only [Finset.mem_singleton]
        grind⟩)
      (by unfold meets; decide) (by unfold meets; decide) (by unfold meets; decide +kernel)
end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof

lemma interpolate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (uk : k ≤ 6) (S : Family) (a : Word) (ha : a ∈ S)
    (small : S.card ≤ k) (u : Word → E) :
    ∃ L : Space →ᵃ[ℝ] E, (∀ x y, same k x y → L x = L y) ∧
      ∀ s ∈ S, ∃ x, x 0 ≤ 2 ∧ L x = u s := by
  let T := S.erase a
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥T) (β := Fin (k-1)) (by
    rw [Fintype.card_coe,Fintype.card_fin,Finset.card_erase_of_mem ha]
    omega)
  let g (j : ↥T) : Fin 5 := ⟨(e j).val,by omega⟩
  have inj : Function.Injective g := fun _ _ h => e.injective (Fin.ext (congrArg (fun i : Fin 5 => i.val) h))
  let M : Space →ₗ[ℝ] E := ∑ j : ↥T,
    (axis (g j)).toLinearMap.smulRight (u j.val - u a)
  let L : Space →ᵃ[ℝ] E := ⟨fun x => M x + u a,M,by
    intro p v
    simp [add_assoc]⟩
  have eq (x : Space) : L x = (∑ j : ↥T, x (g j) • (u j.val - u a)) + u a := by
    change M x + u a = _
    rw [show M x = _ from LinearMap.sum_apply _ _ _]
    rfl
  refine ⟨L,?_,?_⟩
  · intro x y h
    rw [eq,eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [h (g j) (by dsimp [g]; omega)]
  · intro s hs
    by_cases h : s = a
    · subst s
      exact ⟨0, by norm_num, by simp [eq]⟩
    let i : ↥T := ⟨s,Finset.mem_erase.mpr ⟨h,hs⟩⟩
    refine ⟨EuclideanSpace.single (g i) 1,?_,?_⟩
    · rw [EuclideanSpace.single,PiLp.single_apply]
      split <;> norm_num
    · rw [eq,Finset.sum_eq_single i]
      · simp [i]
      · intro j _ ne
        simp [inj.ne ne]
      · simp

lemma sliced {C : Code} {d k : ℕ} (he : ∅ ∈ C) (r : RealizableIn C d)
    (lk : 2 ≤ k) (uk : k ≤ 6) (S : Family) (someS : S.Nonempty)
    (small : S.card ≤ k) (valid : (S : Code) ⊆ C) :
    ∃ (B : Code) (V : Fin 5 → Set Space), ∅ ∈ B ∧ (S : Code) ⊆ B ∧ B ⊆ C ∧
      Codes B V ∧ (∀ i, IsClosed (V i) ∧ Convex ℝ (V i)) ∧
      (∀ x y, same k x y → ∀ i, x ∈ V i ↔ y ∈ V i) := by
  classical
  obtain ⟨U,h,g⟩ := r
  have init (s : Word) : ∃ x, s ∈ S → ∀ i, x ∈ U i ↔ i ∈ s := by
    by_cases hs : s ∈ S
    · obtain ⟨x,hx⟩ := (h s).mp (valid hs)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose u hu using init
  obtain ⟨a,ha⟩ := someS
  obtain ⟨L,eq,hit⟩ := interpolate uk S a ha small u
  let V (i) := {x : Space | x 0 ≤ 2} ∩ L ⁻¹' U i
  let B : Code := {s | ∃ x, ∀ i, x ∈ V i ↔ i ∈ s}
  refine ⟨B,V,?_,?_,?_,fun _ => Iff.rfl,?_,?_⟩
  · let z : Space := EuclideanSpace.single 0 3
    have hz : ¬ z 0 ≤ 2 := by norm_num [z]
    exact ⟨z,fun i => ⟨fun hi => (hz hi.1).elim,fun hi => (Finset.notMem_empty i hi).elim⟩⟩
  · intro s hs
    obtain ⟨x,hx,hl⟩ := hit s hs
    refine ⟨x,fun i => ?_⟩
    change x 0 ≤ 2 ∧ L x ∈ U i ↔ _
    rw [hl,hu s hs i,and_iff_right hx]
  · rintro s ⟨x,hx⟩
    by_cases hc : x 0 ≤ 2
    · exact (h s).mpr ⟨L x,fun i => ⟨fun hi => (hx i).mp ⟨hc,hi⟩,
        fun hi => ((hx i).mpr hi).2⟩⟩
    · have es := Finset.eq_empty_of_forall_notMem (s := s) (fun i hi => hc ((hx i).mpr hi).1)
      rwa [es]
  · intro i
    exact ⟨(isClosed_le (axis 0).continuous continuous_const).inter
      ((g i).1.preimage L.continuous_of_finiteDimensional),
      (convex_halfSpace_le (axis 0).toLinearMap.isLinear 2).inter ((g i).2.affine_preimage L)⟩
  · intro x y hs i
    change x 0 ≤ 2 ∧ L x ∈ U i ↔ y 0 ≤ 2 ∧ L y ∈ U i
    rw [eq x y hs,hs 0 (by change 0 + 1 < k; omega)]

end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof

def safe (C : Code) (E : Family) :=
  ∀ s ∈ E, s ∈ C → s ⊆ ({0,1,2,3} : Word) ∧
    ∀ t ∈ C, t ⊆ ({0,1,2,3} : Word) → t ∩ s ∈ C

def capacity (k : ℕ) (E : Family) :=
  k ≤ 4 ∨ (k ≤ 5 ∧ ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, a = b ∨ a = c ∨ b = c) ∨ E = ∅

lemma fill {B C : Code} (he : ∅ ∈ C) (sub : B ⊆ C) (ab : ({0,1,2,3} : Word) ∈ B)
    {V : Fin 5 → Set Space} (h : Codes B V) (g : ∀ i, IsClosed (V i) ∧ Convex ℝ (V i))
    {k : ℕ} (fixed : ∀ x y, same k x y → ∀ i, x ∈ V i ↔ y ∈ V i)
    (E : Family) (extra : ∀ s ∈ C, s ∉ B → s ∈ E) (ok : safe C E) (room : capacity k E) :
    RealizableIn C 5 := by
  classical
  let act (s : C) := s.val ∉ B
  have ex (s : C) (hs : act s) := extra _ s.property hs
  have cap : fits k act := by
    rcases room with hk|⟨hk,few⟩|em
    · exact Or.inl hk
    · refine Or.inr (Or.inl ⟨hk,fun s hs t ht u hu => ?_⟩)
      rcases few _ (ex s hs) _ (ex t ht) _ (ex u hu) with a|a|a
      · exact Or.inl (Subtype.ext a)
      · exact Or.inr (Or.inl (Subtype.ext a))
      · exact Or.inr (Or.inr (Subtype.ext a))
    · exact Or.inr (Or.inr fun s hs => Finset.notMem_empty _ (em ▸ ex s hs))
  let b (s : C) : Word := if act s then {0,1,2,3} else s.val
  have base (s) : b s ∈ B := by
    dsimp [b]
    split
    · exact ab
    · exact not_not.mp (by assumption)
  choose p hp using fun s => (h _).mp (base s)
  obtain ⟨q,f,eq,sep⟩ := frame k act p cap
  have seen (s) (i) : q s ∈ V i ↔ i ∈ b s := (fixed _ _ (eq s) i).trans (hp s i)
  let O (s : C) := ⋂ i, ⋂ (_ : i ∉ b s), (V i)ᶜ
  refine caps he V g (fun z t ht => sub ((h t).mpr ⟨z,ht⟩)) act q f sep ?_ ?_ O
    (fun _ _ => isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      (g i).1.isOpen_compl) ?_ ?_
  · intro s i hi
    apply (seen s i).mpr
    by_cases ac : act s
    · rw [show b s = _ from if_pos ac]
      exact (ok _ (ex s ac) s.property).1 hi
    · simpa [b,ac] using hi
  · intro s hs i hi
    simpa [b,hs] using (seen s i).mp hi
  · exact fun s _ => mem_iInter₂.mpr fun i hi => fun h' => hi ((seen s i).mp h')
  · intro s hs z hz t ht
    apply (ok _ (ex s hs) s.property).2 t (sub ((h t).mpr ⟨z,ht⟩))
    have le : t ⊆ b s := by
      intro i hi
      by_contra bad
      exact mem_iInter₂.mp hz i bad ((ht i).mpr hi)
    simpa [b,hs] using le

lemma getCore {B C : Code} (he : ∅ ∈ B) (h : B ⊆ C) (mx : Maxima C F15)
    (f : (F15 : Code) ⊆ B) (r : RealizableIn B 5) : (K15 : Code) ⊆ B := by
  apply need15 B he _ 5 r
  intro s
  constructor
  · intro hs
    exact ⟨f hs,fun _ ht le => ((mx s).mp hs).2 (h ht) le⟩
  · intro ms
    obtain ⟨t,ht,sub⟩ := mx.upper (h ms.1)
    exact (Finset.Subset.antisymm sub (ms.2 (f ht) sub)) ▸ ht

open Classical in
noncomputable def backup (C : Code) (s t : Word) := if s ∈ C then s else t

def options15 : Family := {{2},{1,2},{3},{0,3},{2,3},{0,2,3},{1,2,3}}

lemma viaSeeds {C : Code} {d : ℕ} (he : ∅ ∈ C) (mx : Maxima C F15)
    (val : ∀ s ∈ C, s ∈ face) (r : RealizableIn C d)
    (X E : Family) (k : ℕ) (uk : k ≤ 6) (sz : X.card + 2 ≤ k)
    (acc : ∀ s ∈ options15, s ∈ C → s ∈ X ∨ s ∈ E)
    (ok : safe C E) (room : capacity k E)
    (get : ∀ B : Code, B ⊆ C → RealizableIn B 5 →
      (∀ s ∈ X, backup C s {0,1,2,3} ∈ B) →
      ({0,2,4} : Word) ∈ B → ({1,3,4} : Word) ∈ B → ({0,1,2,3} : Word) ∈ B) :
    RealizableIn C 5 := by
  classical
  let a := backup C {2,4} {0,2,4}
  let b := backup C {3,4} {1,3,4}
  let w (s) := backup C s {0,1,2,3}
  let S := insert a (insert b (X.image w))
  have holds (s t : Word) (ht : t ∈ F15) : backup C s t ∈ C := by
    unfold backup
    split
    · assumption
    · exact mx.holds ht
  have valid : (S : Code) ⊆ C := by
    intro s hs
    rcases Finset.mem_insert.mp hs with eq|hs
    · rw [eq]
      exact holds _ _ (by decide)
    rcases Finset.mem_insert.mp hs with eq|hs
    · rw [eq]
      exact holds _ _ (by decide)
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hs
    exact holds _ _ (by decide)
  have size : S.card ≤ k := by
    have first := Finset.card_insert_le a (insert b (X.image w))
    have second := Finset.card_insert_le b (X.image w)
    have third : (X.image w).card ≤ X.card := Finset.card_image_le
    unfold S
    omega
  obtain ⟨B,V,be,sb,bc,h,g,fixed⟩ := sliced he r (by omega : 2 ≤ k) uk S
    ⟨a,Finset.mem_insert_self _ _⟩ size valid
  have xb (s) (hs : s ∈ X) : w s ∈ B :=
    sb (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem w hs)))
  have rb : RealizableIn B 5 := ⟨V,h,g⟩
  have ba : a ∈ B := sb (Finset.mem_insert_self _ _)
  have bb : b ∈ B := sb (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨u,v,z⟩ := plusI rb (fun s hs => val _ (bc hs)) a b ba bb
    (by unfold a backup; split <;> decide) (by unfold b backup; split <;> decide)
  have ab := get B bc rb xb u v
  have core := getCore be bc mx (by
    intro s hs
    change s ∈ F15 at hs
    simp only [F15,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> assumption) rb
  refine fill he bc ab h g fixed E ?_ ok room
  intro s hs nf
  have cases : ∀ t ∈ face, t ∈ K15 ∨ t = {2,4} ∨ t = {3,4} ∨ t ∈ options15 := by decide +kernel
  rcases cases s (val s hs) with h|rfl|rfl|h
  · exact (nf (core h)).elim
  · exact (nf (by simpa [a,backup,hs] using ba)).elim
  · exact (nf (by simpa [b,backup,hs] using bb)).elim
  rcases acc s h hs with hx|hx
  · exact (nf (by simpa [w,backup,hs] using xb s hx)).elim
  · exact hx

end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof



variable {C : Code}

lemma covered (X E M : Family) (bad : ∀ s ∈ M, s ∉ C) (all : options15 ⊆ X ∪ E ∪ M) :
    ∀ s ∈ options15, s ∈ C → s ∈ X ∨ s ∈ E := by
  intro s hs hc
  exact Finset.mem_union.mp ((Finset.mem_union.mp (all hs)).resolve_right
    (fun h => bad _ h hc))

lemma safeExt (val : ∀ s ∈ C, s ∈ face) (need : (K15 : Code) ⊆ C)
    (E : Family) (ext : E ⊆ options15)
    (ca : ({1,2} : Word) ∈ E ∨ ({1,2,3} : Word) ∈ E ∨ ({0,2,3} : Word) ∈ E ∨
        ({2,3} : Word) ∈ E → ({2} : Word) ∈ C)
    (db : ({0,3} : Word) ∈ E ∨ ({1,2,3} : Word) ∈ E ∨ ({0,2,3} : Word) ∈ E ∨
        ({2,3} : Word) ∈ E → ({3} : Word) ∈ C)
    (pair : ({0,2,3} : Word) ∈ E ∨ ({1,2,3} : Word) ∈ E →
        ({0,2,3} : Word) ∈ C → ({1,2,3} : Word) ∈ C → ({2,3} : Word) ∈ C) :
    safe C E := by
  have test : ∀ s ∈ options15, s ⊆ ({0,1,2,3} : Word) ∧
      ∀ t ∈ face, t ⊆ ({0,1,2,3} : Word) →
        t ∩ s = s ∨ t ∩ s = t ∨ t ∩ s ∈ K15 ∨
        (t ∩ s = {2} ∧ (s = {1,2} ∨ s = {1,2,3} ∨ s = {0,2,3} ∨ s = {2,3})) ∨
        (t ∩ s = {3} ∧ (s = {0,3} ∨ s = {1,2,3} ∨ s = {0,2,3} ∨ s = {2,3})) ∨
        (t ∩ s = {2,3} ∧ ((s = {0,2,3} ∧ t = {1,2,3}) ∨
          (s = {1,2,3} ∧ t = {0,2,3}))) := by decide +kernel
  intro s hs sc
  obtain ⟨le,h⟩ := test s (ext hs)
  refine ⟨le,fun t ht lt => ?_⟩
  rcases h t (val t ht) lt with e|e|hit|⟨e,w⟩|⟨e,w⟩|⟨e,w⟩
  · rwa [e]
  · rwa [e]
  · exact need hit
  · rw [e]
    apply ca
    grind only
  · rw [e]
    apply db
    grind only
  · rw [e]
    rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pair (Or.inl hs) sc ht
    · exact pair (Or.inr hs) ht sc

lemma getBy6 (val : ∀ s ∈ C, s ∈ face) (gc : gap C) (nc : ({2} : Word) ∉ C)
    {X : Family} (six : ({1,2} : Word) ∈ X)
    (B : Code) (sub : B ⊆ C) (rb : RealizableIn B 5)
    (hits : ∀ s ∈ X, backup C s {0,1,2,3} ∈ B)
    (u : ({0,2,4} : Word) ∈ B) (_v : ({1,3,4} : Word) ∈ B) : ({0,1,2,3} : Word) ∈ B := by
  have h := hits _ six
  unfold backup at h
  split at h
  · apply from6 rb (fun s hs => val s (sub hs)) _ (fun hs => nc (sub hs)) h u
    unfold gap at *
    exact gc.imp (fun m y => m (sub y)) (fun t => t.imp (fun m y => m (sub y)) (fun m y => m (sub y)))
  · exact h

lemma getBy9 (val : ∀ s ∈ C, s ∈ face) (gc : gap C) (nd : ({3} : Word) ∉ C)
    {X : Family} (nine : ({0,3} : Word) ∈ X)
    (B : Code) (sub : B ⊆ C) (rb : RealizableIn B 5)
    (hits : ∀ s ∈ X, backup C s {0,1,2,3} ∈ B)
    (_u : ({0,2,4} : Word) ∈ B) (v : ({1,3,4} : Word) ∈ B) : ({0,1,2,3} : Word) ∈ B := by
  have h := hits _ nine
  unfold backup at h
  split at h
  · apply from9 rb (fun s hs => val s (sub hs)) _ (fun hs => nd (sub hs)) h v
    unfold gap at *
    exact gc.imp (fun m y => m (sub y)) (fun t => t.imp (fun m y => m (sub y)) (fun m y => m (sub y)))
  · exact h

lemma small4 (he : ∅ ∈ C) (mx : Maxima C F15) (need : (K15 : Code) ⊆ C)
    (val : ∀ s ∈ C, s ∈ face) (gc : gap C) {d : ℕ} (r : RealizableIn C d)
    (hc : ({2} : Word) ∈ C) (hd : ({3} : Word) ∉ C) :
    RealizableIn C 5 := by
  have ok : safe C {{2},{1,2}} :=
    safeExt val need _ (by decide) (fun _ => hc)
      (by intro h; exact (absurd h (by decide))) (by intro h; exact (absurd h (by decide)))
  have g := gc
  rcases g with h|h|h
  · refine viaSeeds he mx val r {{0,3},{0,2,3},{1,2,3}} {{2},{1,2}} 5 (by decide) (by decide)
      (covered _ _ {{3},{2,3}} ?_ (by decide)) ok (by unfold capacity; decide)
      (getBy9 val gc hd (by decide))
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl <;> assumption
  · refine viaSeeds he mx val r {{0,3},{2,3},{1,2,3}} {{2},{1,2}} 5 (by decide) (by decide)
      (covered _ _ {{3},{0,2,3}} ?_ (by decide)) ok (by unfold capacity; decide)
      (getBy9 val gc hd (by decide))
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl <;> assumption
  · refine viaSeeds he mx val r {{0,3},{2,3},{0,2,3}} {{2},{1,2}} 5 (by decide) (by decide)
      (covered _ _ {{3},{1,2,3}} ?_ (by decide)) ok (by unfold capacity; decide)
      (getBy9 val gc hd (by decide))
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl <;> assumption
lemma small8 (he : ∅ ∈ C) (mx : Maxima C F15) (need : (K15 : Code) ⊆ C)
    (val : ∀ s ∈ C, s ∈ face) (gc : gap C) {d : ℕ} (r : RealizableIn C d)
    (hc : ({2} : Word) ∉ C) (hd : ({3} : Word) ∈ C) :
    RealizableIn C 5 := by
  have ok : safe C {{3},{0,3}} :=
    safeExt val need _ (by decide) (by intro h; exact (absurd h (by decide)))
      (fun _ => hd) (by intro h; exact (absurd h (by decide)))
  have g := gc
  rcases g with h|h|h
  · refine viaSeeds he mx val r {{1,2},{0,2,3},{1,2,3}} {{3},{0,3}} 5 (by decide) (by decide)
      (covered _ _ {{2},{2,3}} ?_ (by decide)) ok (by unfold capacity; decide)
      (getBy6 val gc hc (by decide))
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl <;> assumption
  · refine viaSeeds he mx val r {{1,2},{2,3},{1,2,3}} {{3},{0,3}} 5 (by decide) (by decide)
      (covered _ _ {{2},{0,2,3}} ?_ (by decide)) ok (by unfold capacity; decide)
      (getBy6 val gc hc (by decide))
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl <;> assumption
  · refine viaSeeds he mx val r {{1,2},{2,3},{0,2,3}} {{3},{0,3}} 5 (by decide) (by decide)
      (covered _ _ {{2},{1,2,3}} ?_ (by decide)) ok (by unfold capacity; decide)
      (getBy6 val gc hc (by decide))
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl <;> assumption
lemma small0 (he : ∅ ∈ C) (mx : Maxima C F15) (need : (K15 : Code) ⊆ C)
    (val : ∀ s ∈ C, s ∈ face) (gc : gap C) {d : ℕ} (r : RealizableIn C d)
    (hc : ({2} : Word) ∉ C) (hd : ({3} : Word) ∉ C) :
    RealizableIn C 5 := by
  have ok : safe C ∅ :=
    safeExt val need _ (by decide) (by intro h; exact (absurd h (by decide)))
      (by intro h; exact (absurd h (by decide))) (by intro h; exact (absurd h (by decide)))
  have g := gc
  rcases g with h|h|h
  · refine viaSeeds he mx val r {{1,2},{0,3},{0,2,3},{1,2,3}} ∅ 6 (by decide) (by decide)
      (covered _ _ {{2},{3},{2,3}} ?_ (by decide)) ok (by unfold capacity; decide)
      (getBy6 val gc hc (by decide))
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl <;> assumption
  · refine viaSeeds he mx val r {{1,2},{0,3},{2,3},{1,2,3}} ∅ 6 (by decide) (by decide)
      (covered _ _ {{2},{3},{0,2,3}} ?_ (by decide)) ok (by unfold capacity; decide)
      (getBy6 val gc hc (by decide))
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl <;> assumption
  · refine viaSeeds he mx val r {{1,2},{0,3},{2,3},{0,2,3}} ∅ 6 (by decide) (by decide)
      (covered _ _ {{2},{3},{1,2,3}} ?_ (by decide)) ok (by unfold capacity; decide)
      (getBy6 val gc hc (by decide))
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl <;> assumption

lemma big (he : ∅ ∈ C) (mx : Maxima C F15) (need : (K15 : Code) ⊆ C)
    (val : ∀ s ∈ C, s ∈ face) (gc : gap C) {d : ℕ} (r : RealizableIn C d)
    (hc : ({2} : Word) ∈ C) (hd : ({3} : Word) ∈ C) : RealizableIn C 5 := by
  by_cases both : ({0,2,3} : Word) ∈ C ∧ ({1,2,3} : Word) ∈ C
  · have no : ({2,3} : Word) ∉ C := gc.resolve_right (by simpa using both)
    refine viaSeeds he mx val r {{0,2,3},{1,2,3}} {{2},{1,2},{3},{0,3}} 4
      (by decide) (by decide) (covered _ _ {{2,3}} ?_ (by decide))
      (safeExt val need _ (by decide) (fun _ => hc) (fun _ => hd)
        (by intro h; exact (absurd h (by decide))))
      (by unfold capacity; decide) ?_
    · simpa using no
    · intro B sub rb hits _ _
      apply fromPair rb (fun s hs => val s (sub hs)) (fun h => no (sub h))
      · simpa [backup,both.1] using hits {0,2,3} (by decide)
      · simpa [backup,both.2] using hits {1,2,3} (by decide)
  · refine viaSeeds he mx val r {{0,1,2,3}} options15 3 (by decide) (by decide)
      (fun s hs _ => Or.inr hs) (safeExt val need _ (by decide) (fun _ => hc) (fun _ => hd)
      (fun _ x y => (both ⟨x,y⟩).elim)) (by unfold capacity; decide) ?_
    intro B _ _ hits _ _
    simpa [backup] using hits {0,1,2,3} (by decide)

end PathProof

open Set OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
namespace PathProof



set_option maxHeartbeats 2000000 in
lemma bound15 : Bound F15 := by
  intro C he miss mx d r
  have need := need15 _ he mx d r
  by_cases ha : ({0,1,2} : Word) ∈ C
  · have inc : L15 ⊆ K15 ∪ ({{0,1,2}} : Family) := by decide
    refine make15 C he mx (fun s hs => ?_)
    rcases Finset.mem_union.mp (inc hs) with h|h
    · exact need h
    · rwa [Finset.mem_singleton.mp h]
  by_cases hb : ({0,1,3} : Word) ∈ C
  · have inc : ∀ t ∈ L15, t.image reflect ∈ K15 ∪ ({{0,1,3}} : Family) := by decide +kernel
    apply reversed (by decide +kernel) make15 C he mx
    intro t ht
    rcases Finset.mem_union.mp (inc t ht) with h|h
    · exact need h
    · rwa [Finset.mem_singleton.mp h]
  by_cases g : gap C
  · have val (s) (hs : s ∈ C) : s ∈ face := by
      obtain ⟨t,ht,st⟩ := mx.upper hs
      have all : ∀ a : Word, ∀ b ∈ F15, a ⊆ b → a ≠ {4} → a ≠ {0,1,2} →
          a ≠ {0,1,3} → a ∈ face := by decide +kernel
      exact all s t ht st (fun e => miss (e ▸ hs)) (fun e => ha (e ▸ hs)) (fun e => hb (e ▸ hs))
    by_cases hc : ({2} : Word) ∈ C
    · by_cases hd : ({3} : Word) ∈ C
      · exact big he mx need val g r hc hd
      · exact small4 he mx need val g r hc hd
    · by_cases hd : ({3} : Word) ∈ C
      · exact small8 he mx need val g r hc hd
      · exact small0 he mx need val g r hc hd
  · apply plane he miss mx ha hb
    have inc : planar ⊆ K15 ∪ ({{2,3},{0,2,3},{1,2,3}} : Family) := by decide
    intro s hs
    rcases Finset.mem_union.mp (inc hs) with h|h
    · exact need h
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      unfold gap at g
      grind only

end PathProof

open PathProof
theorem OMA.solution : OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H2_R1.H2 := by
  exact combine
    (standard need0 make0)
    (standard need6 make6)
    (standard need7 make7)
    (standard need12 make12)
    (adj13 make13)
    bound15
    (standard need6_9 make6_9)
    (standard need6_11 make6_11)
    (standard need6_12 make6_12)
    (adj6_13 make6_13)
    (standard need7_11 make7_11)
    (standard need7_12 make7_12)
    (standard need7_13 make7_13)
    (standard need7_14 make7_14)
    (adj13_14 make13_14)
    (standard need6_9_12 make6_9_12)
    (standard need6_11_12 make6_11_12)
    (standard need6_11_13 make6_11_13)
    (standard need7_11_12 make7_11_12)
    (standard need7_11_13 make7_11_13)
    (standard need7_13_14 make7_13_14)
    (standard need7_11_13_14 make7_11_13_14)

