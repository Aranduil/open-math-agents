import OMAStatements.S_mo_146529
import Mathlib

/-!
# A polyhedral certificate for a genus-three splitting
Source: https://mathoverflow.net/questions/146529
Credit: @kumagi

Keep *all* representatives in the unglued dodecahedron. A piece on a
side is a polytope in block coordinates times dodecahedron coordinates.
Pieces need not be graphs. A contact means an equality or just one face
move between two representatives. Two successive contacts must never
change a block coordinate when returning to the same side.

H1 computes the entire boundary, including corners of the vertical walls.
H2 asks for finite polytope data with incidence and coverage tests. It
contains no quotient topology or embedding condition. Only H1 is solved.
-/

namespace OMA.R_mo_146529_R1
open Set Topology OMA.S_mo_146529
noncomputable section

private def core (g : ℕ) (x : V) : Prop :=
  x 0 ∈ Ioo 0 (3*(g:ℝ)+1) ∧ x 1 ∈ Ioo 0 3 ∧ x 2 ∈ Ioo 0 1 ∧
    ∀ i : Fin g, ¬(x 0 ∈ Icc (3*(i.val:ℝ)+1) (3*(i.val:ℝ)+2) ∧ x 1 ∈ Icc 1 2)

private def touch (s t : solid) : Prop := s = t ∨ FacePair s t ∨ FacePair t s

private def contact (R : Bool → Set (block 3 × solid))
    (b : Bool) (x : block 3) (c : Bool) (y : block 3) : Prop :=
  ∃ s t : solid, (x,s) ∈ R b ∧ (y,t) ∈ R c ∧ touch s t

private def pieces {m : ℕ} (P : Bool → Fin m → Finset (V × V)) (b : Bool) :
    Set (block 3 × solid) :=
  {p | (p.1.val, p.2.val) ∈ ⋃ i, convexHull ℝ (↑(P b i) : Set (V × V))}

/-- Exact test for the handlebody boundary, for all genera. -/
def H1 : Prop := ∀ g : ℕ, ∀ x : block g, x.val ∈ frontier (block g) ↔ ¬core g x.val

/-- A finite collection of pieces and a uniform bound on face paths
between the representatives of any one marked point. -/
def H2 : Prop := ∃ m N : ℕ, ∃ P : Bool → Fin m → Finset (V × V),
  let R := pieces P
  (∀ b x, ∃ s, (x,s) ∈ R b) ∧
  (∀ s, ∃ b x, (x,s) ∈ R b) ∧
  (∀ b x s t, (x,s) ∈ R b → (x,t) ∈ R b →
    ∃ w : Fin (N+1) → solid, w 0 = s ∧ w (Fin.last N) = t ∧
      ∀ i : Fin N, touch (w i.castSucc) (w i.succ)) ∧
  (∀ b c x y z, contact R b x c y → contact R c y b z → x = z) ∧
  (∀ b x, (∃ y, contact R b x (!b) y) ↔ ¬core 3 x.val)

theorem core_open (g : ℕ) : IsOpen {x | core g x} := by
  have h (i : Fin g) : IsOpen {x : V | ¬(x 0 ∈ Icc (3*(i.val:ℝ)+1) (3*(i.val:ℝ)+2) ∧
      x 1 ∈ Icc (1:ℝ) 2)} :=
    ((isClosed_Icc.preimage (continuous_apply 0)).inter
      (isClosed_Icc.preimage (continuous_apply 1))).isOpen_compl
  simp only [core, ofPred_and, ofPred_forall]
  exact (isOpen_Ioo.preimage (continuous_apply 0)).inter
    ((isOpen_Ioo.preimage (continuous_apply 1)).inter
    ((isOpen_Ioo.preimage (continuous_apply 2)).inter (isOpen_iInter_of_finite h)))

private lemma core_sub (g : ℕ) : {x | core g x} ⊆ block g := by
  rintro x ⟨a,b,c,d⟩
  exact ⟨Ioo_subset_Icc_self a,Ioo_subset_Icc_self b,Ioo_subset_Icc_self c,
    fun i hi e => d ⟨i,hi⟩ ⟨Ioo_subset_Icc_self e.1,Ioo_subset_Icc_self e.2⟩⟩

private lemma coord {g : ℕ} {x : V} (hx : x ∈ interior (block g)) (j : Fin 3)
    {a b : ℝ} (h : ∀ y ∈ block g, y j ∈ Icc a b) : x j ∈ Ioo a b := by
  rw [← interior_Icc]
  have o : IsOpenMap (fun y : V => y j) := isOpenMap_eval j
  apply interior_mono (show (fun y : V => y j) '' block g ⊆ Icc a b by
    rintro _ ⟨y,m,rfl⟩; exact h y m)
  exact o.image_interior_subset _ ⟨x,hx,rfl⟩

private lemma inside {g : ℕ} {x : V} (hx : x ∈ interior (block g)) : core g x := by
  refine ⟨coord hx 0 fun _ h => h.1,coord hx 1 fun _ h => h.2.1,
    coord hx 2 fun _ h => h.2.2.1,?_⟩
  intro i
  let f : ℝ × ℝ → V := fun t => ![t.1,t.2,x 2]
  have fc : Continuous f := by
    apply continuous_pi; intro j; fin_cases j <;> simp [f] <;> fun_prop
  let a := 3*(i.val:ℝ)
  have sub : f ⁻¹' interior (block g) ⊆ (Ioo (a+1) (a+2) ×ˢ Ioo (1:ℝ) 2)ᶜ :=
    fun t h => (interior_subset (show f t ∈ interior (block g) from h)).2.2.2 i i.isLt
  have e : f (x 0,x 1) = x := by ext j; fin_cases j <;> rfl
  have w := interior_maximal sub (isOpen_interior.preimage fc)
    (show (x 0,x 1) ∈ f ⁻¹' interior (block g) by rw [mem_preimage,e]; exact hx)
  rw [interior_compl,closure_prod_eq,closure_Ioo (by linarith : a+1 ≠ a+2),
    closure_Ioo (by norm_num : (1:ℝ) ≠ 2)] at w
  exact w

theorem H1_holds : H1 := by
  intro g x
  change x.val ∈ closure (block g) \ interior (block g) ↔ _
  exact ⟨fun h c => h.2 (interior_maximal (core_sub g) (core_open g) c),
    fun h => ⟨subset_closure x.property,fun a => h (inside a)⟩⟩

private lemma closed_block (g : ℕ) : IsClosed (block g) := by
  have h (i : ℕ) : IsClosed {x : V | i < g →
      ¬(x 0 ∈ Ioo (3*(i:ℝ)+1) (3*(i:ℝ)+2) ∧ x 1 ∈ Ioo 1 2)} := by
    by_cases hi : i < g
    · simp only [hi, true_implies]
      exact ((isOpen_Ioo.preimage (continuous_apply 0)).inter
        (isOpen_Ioo.preimage (continuous_apply 1))).isClosed_compl
    · simp [hi]
  simp only [ofPred_forall] at h
  unfold block
  simp only [ofPred_and,ofPred_forall]
  exact (isClosed_Icc.preimage (continuous_apply 0)).inter
    ((isClosed_Icc.preimage (continuous_apply 1)).inter
    ((isClosed_Icc.preimage (continuous_apply 2)).inter (isClosed_iInter h)))

private lemma closed_solid : IsClosed solid := by
  have h (v : V) : IsClosed {x : V | FaceNormal v → dotProduct v x ≤ 1} := by
    by_cases hv : FaceNormal v
    · simp only [hv,true_implies]
      exact isClosed_le (continuous_const.dotProduct continuous_id) continuous_const
    · simp [hv]
  rw [solid,ofPred_forall]
  exact isClosed_iInter h

private lemma compact_pieces {m : ℕ} (P : Bool → Fin m → Finset (V × V)) (b : Bool) :
    IsCompact (pieces P b) := by
  apply ((closed_block 3).isClosedEmbedding_subtypeVal.prodMap
    closed_solid.isClosedEmbedding_subtypeVal).isCompact_preimage
    (K := ⋃ i, convexHull ℝ (↑(P b i) : Set (V × V)))
  exact isCompact_iUnion fun i => (P b i).finite_toSet.isCompact_convexHull ℝ

private lemma finite_normals : {v | FaceNormal v}.Finite := by
  let φ := (1 + Real.sqrt 5) / 2
  have h : (⋃ a ∈ ({-1,1} : Set ℝ), ⋃ b ∈ ({-φ,φ} : Set ℝ),
      ({![0,a,b],![b,0,a],![a,b,0]} : Set V)).Finite := by
    apply Finite.biUnion (by simp)
    intro a _
    apply Finite.biUnion (by simp)
    intro b _
    simp
  refine h.subset ?_
  rintro v ⟨a,b,h₁,h₂,h₃⟩
  exact mem_iUnion₂.mpr ⟨a,by simpa using h₁,mem_iUnion₂.mpr
    ⟨b,by simpa [φ] using h₂,by simpa using h₃⟩⟩

private lemma closed_pair : IsClosed {p : solid × solid | FacePair p.1 p.2} := by
  classical
  let F := finite_normals.toFinset
  let T (v : V) := {p : solid × solid | dotProduct v p.1.val = 1 ∧
    p.2.val = opposite v p.1.val}
  have e : {p : solid × solid | FacePair p.1 p.2} = ⋃ v ∈ F, T v := by
    ext p; simp [FacePair,F,T]; exact exists_congr fun _ => and_left_comm
  rw [e]
  apply isClosed_biUnion_finset
  intro v _
  have a : Continuous (fun p : solid × solid => p.1.val) := continuous_fst.subtype_val
  have d : Continuous (fun p : solid × solid => opposite v p.1.val) := by
    unfold opposite
    dsimp only
    have h := (crossProduct ((Real.sqrt (dotProduct v v))⁻¹ • v)).continuous_of_finiteDimensional
    fun_prop
  exact (isClosed_eq (continuous_const.dotProduct a) continuous_const).inter
    (isClosed_eq continuous_snd.subtype_val d)

private lemma closed_touch : IsClosed {p : solid × solid | touch p.1 p.2} :=
  (isClosed_eq continuous_fst continuous_snd).union
    (closed_pair.union (closed_pair.preimage continuous_swap))

section Charts
variable {R : Bool → Set (block 3 × solid)}

private lemma compact_contact (hr : ∀ b, IsCompact (R b)) (b c : Bool) :
    IsCompact {p : block 3 × block 3 | contact R b p.1 c p.2} := by
  let A := (R b ×ˢ R c) ∩
    {p : (block 3 × solid) × (block 3 × solid) | touch p.1.2 p.2.2}
  have ha : IsCompact A := ((hr b).prod (hr c)).inter_right
    (closed_touch.preimage (continuous_fst.snd.prodMk continuous_snd.snd))
  have e : {p : block 3 × block 3 | contact R b p.1 c p.2} =
      (fun p : (block 3 × solid) × (block 3 × solid) => (p.1.1,p.2.1)) '' A := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨s,t,u,v,w⟩
      exact ⟨((x,s),(y,t)),⟨⟨u,v⟩,w⟩,rfl⟩
    · rintro ⟨⟨⟨x,s⟩,⟨y,t⟩⟩,⟨⟨u,v⟩,w⟩,eq⟩
      rw [← eq]
      exact ⟨s,t,u,v,w⟩
  rw [e]
  exact ha.image (continuous_fst.fst.prodMk continuous_snd.fst)

private lemma reverse_contact {b c : Bool} {x y : block 3}
    (h : contact R b x c y) : contact R c y b x := by
  obtain ⟨s,t,r,l,a | a | a⟩ := h
  · exact ⟨t,s,l,r,Or.inl a.symm⟩
  · exact ⟨t,s,l,r,Or.inr (Or.inr a)⟩
  · exact ⟨t,s,l,r,Or.inr (Or.inl a)⟩

private lemma self_contact (hx : ∀ b x, ∃ s, (x,s) ∈ R b) (b : Bool) (x : block 3) :
    contact R b x b x := by
  obtain ⟨s,h⟩ := hx b x
  exact ⟨s,s,h,h,Or.inl rfl⟩

private lemma chain_contact
    (hx : ∀ b x, ∃ s, (x,s) ∈ R b)
    (hu : ∀ b c x y z, contact R b x c y → contact R c y b z → x = z)
    {b c d : Bool} {x y z : block 3}
    (p : contact R b x c y) (q : contact R c y d z) : contact R b x d z := by
  by_cases a : b = c
  · subst c
    rw [hu b b x y y p (self_contact hx b y)]
    exact q
  by_cases e : c = d
  · subst d
    rw [← hu c c y y z (self_contact hx c y) q]
    exact p
  have eq : b = d := by cases b <;> cases c <;> cases d <;> simp_all
  subst d
  rw [hu b c x y z p q]
  exact self_contact hx b z

theorem propagate
    (hx : ∀ b x, ∃ s, (x,s) ∈ R b)
    (hs : ∀ s, ∃ b x, (x,s) ∈ R b)
    (hu : ∀ b c x y z, contact R b x c y → contact R c y b z → x = z)
    {s t : solid} (h : Relation.EqvGen FacePair s t) :
    ∀ b c x y, (x,s) ∈ R b → (y,t) ∈ R c → contact R b x c y := by
  induction h with
  | rel s t h => exact fun _ _ _ _ u v => ⟨s,t,u,v,Or.inr (Or.inl h)⟩
  | refl s => exact fun _ _ _ _ u v => ⟨s,s,u,v,Or.inl rfl⟩
  | symm _ _ _ ih => exact fun _ _ _ _ u v => reverse_contact (ih _ _ _ _ v u)
  | trans _ t _ _ _ ih jh =>
    obtain ⟨d,z,r⟩ := hs t
    exact fun _ _ _ _ u v => chain_contact hx hu (ih _ _ _ _ u r) (jh _ _ _ _ r v)

private lemma touch_eq {s t : solid} (h : touch s t) :
    Quot.mk FacePair s = Quot.mk FacePair t := by
  rcases h with h|h|h
  · rw [h]
  · exact Quot.sound h
  · exact (Quot.sound h).symm

private lemma path_eq (N : ℕ) (w : Fin (N+1) → solid)
    (h : ∀ i : Fin N, touch (w i.castSucc) (w i.succ)) :
    Quot.mk FacePair (w 0) = Quot.mk FacePair (w (Fin.last N)) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    have first := ih (fun i => w i.castSucc) fun i => h i.castSucc
    exact first.trans (touch_eq (h (Fin.last n)))

private lemma descend (hr : ∀ b, IsCompact (R b))
    (hx : ∀ b x, ∃ s, (x,s) ∈ R b)
    (he : ∀ b x s t, (x,s) ∈ R b → (x,t) ∈ R b → Quot.mk FacePair s = Quot.mk FacePair t) :
    ∃ f : Bool → block 3 → WeberSeifert, (∀ b, Continuous (f b)) ∧
      ∀ b x s, (x,s) ∈ R b → f b x = Quot.mk FacePair s := by
  choose lift hl using hx
  let f (b : Bool) (x : block 3) := Quot.mk FacePair (lift b x)
  have e : ∀ b x s, (x,s) ∈ R b → f b x = Quot.mk FacePair s :=
    fun b x s h => he b x _ _ (hl b x) h
  refine ⟨f,?_,e⟩
  intro b
  let : CompactSpace (R b) := isCompact_iff_compactSpace.mp (hr b)
  let π : R b → block 3 := fun p => p.val.1
  have cp : Continuous π := continuous_subtype_val.fst
  have surj : Function.Surjective π := fun x => ⟨⟨(x,lift b x),hl b x⟩,rfl⟩
  apply (cp.isClosedMap.isQuotientMap cp surj).continuous_iff.mpr
  rw [show f b ∘ π = fun p : R b => Quot.mk FacePair p.val.2 from
    funext fun p => e _ _ _ p.property]
  exact continuous_quot_mk.comp continuous_subtype_val.snd

private lemma contact_iff
    (hx : ∀ b x, ∃ s, (x,s) ∈ R b)
    (hs : ∀ s, ∃ b x, (x,s) ∈ R b)
    (hu : ∀ b c x y z, contact R b x c y → contact R c y b z → x = z)
    {f : Bool → block 3 → WeberSeifert}
    (hf : ∀ b x s, (x,s) ∈ R b → f b x = Quot.mk FacePair s)
    (b c : Bool) (x y : block 3) : contact R b x c y ↔ f b x = f c y := by
  constructor
  · rintro ⟨s,t,u,v,w⟩
    rw [hf _ _ _ u,hf _ _ _ v]
    exact touch_eq w
  · intro h
    obtain ⟨s,u⟩ := hx b x
    obtain ⟨t,v⟩ := hx c y
    rw [hf _ _ _ u,hf _ _ _ v] at h
    exact propagate hx hs hu (Quot.eq.mp h) b c x y u v

/-- Restrict a compact relation to a closed set and project. -/
private lemma closed_fiber {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {T : Set (X × Y)} (ht : IsCompact T) {A : Set X} (ha : IsClosed A) :
    IsClosed {y | ∃ x ∈ A, (x,y) ∈ T} := by
  have e : {y | ∃ x ∈ A, (x,y) ∈ T} = Prod.snd '' (T ∩ Prod.fst ⁻¹' A) := by
    ext y
    constructor
    · rintro ⟨x,u,v⟩; exact ⟨(x,y),⟨v,u⟩,rfl⟩
    · rintro ⟨⟨x,z⟩,⟨v,u⟩,e⟩
      rw [← e]
      exact ⟨x,u,v⟩
  rw [e]
  exact ((ht.inter_right (ha.preimage continuous_fst)).image continuous_snd).isClosed

/-- Saturate once by contact, then take every representative of every
resulting point. The union over two sides is the full quotient preimage. -/
private lemma closed_chart
    (hr : ∀ b, IsCompact (R b)) (hs : ∀ s, ∃ b x, (x,s) ∈ R b)
    {f : Bool → block 3 → WeberSeifert}
    (hf : ∀ b x s, (x,s) ∈ R b → f b x = Quot.mk FacePair s)
    (hc : ∀ b c x y, contact R b x c y ↔ f b x = f c y)
    (b : Bool) : IsClosedMap (f b) := by
  intro A ha
  let D (c : Bool) := {y | ∃ x ∈ A, contact R b x c y}
  have hd (c : Bool) : IsClosed (D c) := closed_fiber (compact_contact hr b c) ha
  apply (isQuotientMap_quot_mk (r := FacePair)).isCoinducing.isClosed_preimage.mp
  have eq : Quot.mk FacePair ⁻¹' (f b '' A) = ⋃ c, {s | ∃ y ∈ D c, (y,s) ∈ R c} := by
    ext s
    constructor
    · rintro ⟨x,u,v⟩
      obtain ⟨c,y,w⟩ := hs s
      exact mem_iUnion.mpr ⟨c,y,⟨x,u,(hc _ _ _ _).mpr (v.trans (hf c y s w).symm)⟩,w⟩
    · intro h
      obtain ⟨c,y,⟨x,u,v⟩,w⟩ := mem_iUnion.mp h
      exact ⟨x,u,((hc _ _ _ _).mp v).trans (hf c y s w)⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun c => closed_fiber (hr c) (hd c)

theorem assemble (h1 : H1) (hr : ∀ b, IsCompact (R b))
    (hx : ∀ b x, ∃ s, (x,s) ∈ R b)
    (hs : ∀ s, ∃ b x, (x,s) ∈ R b)
    (he : ∀ b x s t, (x,s) ∈ R b → (x,t) ∈ R b → Quot.mk FacePair s = Quot.mk FacePair t)
    (hu : ∀ b c x y z, contact R b x c y → contact R c y b z → x = z)
    (hw : ∀ b x, (∃ y, contact R b x (!b) y) ↔ ¬core 3 x.val) :
    Splits WeberSeifert 3 := by
  obtain ⟨f,cf,hf⟩ := descend hr hx he
  have hc := contact_iff hx hs hu hf
  have emb (b : Bool) : IsEmbedding (f b) := by
    refine (IsClosedEmbedding.of_continuous_injective_isClosedMap (cf b) ?_
      (closed_chart hr hs hf hc b)).isEmbedding
    intro x y e
    exact hu b b x y y ((hc b b x y).mpr e) (self_contact hx b y)
  have seam (b : Bool) :
      range (f b) ∩ range (f (!b)) = f b '' {x | x.val ∈ frontier (block 3)} := by
    ext z
    constructor
    · rintro ⟨⟨x,rfl⟩,⟨y,h⟩⟩
      exact ⟨x,(h1 3 x).mpr ((hw b x).mp ⟨y,(hc _ _ _ _).mpr h.symm⟩),rfl⟩
    · rintro ⟨x,h,rfl⟩
      obtain ⟨y,t⟩ := (hw b x).mpr ((h1 3 x).mp h)
      exact ⟨⟨x,rfl⟩,⟨y,((hc _ _ _ _).mp t).symm⟩⟩
  refine ⟨f false,f true,emb false,emb true,?_,seam false,?_⟩
  · apply eq_univ_of_forall
    intro z
    obtain ⟨s,rfl⟩ := (isQuotientMap_quot_mk (r := FacePair)).surjective z
    obtain ⟨b,x,h⟩ := hs s
    cases b
    · exact Or.inl ⟨x,hf _ _ _ h⟩
    · exact Or.inr ⟨x,hf _ _ _ h⟩
  · rw [inter_comm]
    exact seam true

end Charts
end
theorem main : H1 → H2 → type_of% @OMA.S_mo_146529.main := by
  intro h1 h2
  obtain ⟨m,N,P,hx,hs,hp,hu,hw⟩ := h2
  refine assemble h1 (compact_pieces P) hx hs ?_ hu hw
  intro b x s t u v
  obtain ⟨w,rfl,rfl,h⟩ := hp b x s t u v
  exact path_eq N w h

end OMA.R_mo_146529_R1
